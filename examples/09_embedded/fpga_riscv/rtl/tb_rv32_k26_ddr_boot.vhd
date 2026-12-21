-- tb_rv32_k26_ddr_boot: pre-silicon rehearsal of the EXACT KV260 bring-up path.
--
-- Unlike tb_rv32_simpleos_boot_axi (which wires a behavioral slave straight to
-- the core's mem_* port), this testbench drives soc_top_rv32_k26_ddr -- the real
-- PL top -- so it exercises the two pieces that only exist on silicon:
--
--   1. rv32_axi4_mem_adapter, turning mem_* into full AXI4 (AW/W/B/AR/R) and
--      REMAPPING core 0x80000000/0x88000000 into the DDR aperture, because on
--      ZynqMP 0x80000000+ is not memory. The AXI4 slave model here therefore
--      backs DDR at G_DDR_BASE, and the boot only works if the remap is right.
--   2. rv32_ctrl_obs_slave, the AXI4-Lite control/observation path. The
--      transcript below is recovered the SAME way the board flow recovers it:
--      poll UART_COUNT, then read the capture buffer over AXI-Lite. Nothing is
--      tapped from inside the DUT. If this transcript is right, the JTAG
--      readout on silicon is reading a path already proven here.
--
-- The AXI slave injects varying wait-states on both channels so the adapter is
-- never tested against an unrealistically prompt memory.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.textio.all;
use ieee.std_logic_textio.all;
use std.env.all;

entity tb_rv32_k26_ddr_boot is
  generic (
    G_GARBAGE_FILL : boolean := false;
    G_MARKER       : string := "TEST PASSED";
    -- Physical byte addresses after the core's DDR remap. Zero bytes disable tracing.
    G_TRACE_BASE   : natural := 0;
    G_TRACE_BYTES  : natural := 0
  );
end entity tb_rv32_k26_ddr_boot;

architecture sim of tb_rv32_k26_ddr_boot is
  constant DDR_BASE   : unsigned(31 downto 0) := x"10000000";
  constant RDISK_OFF  : unsigned(31 downto 0) := x"08000000";
  constant RAM_WORDS  : natural := 4194304;   -- 16 MiB
  constant RDISK_WORDS: natural := 262144;    -- 1 MiB

  signal clk   : std_logic := '0';
  signal rst_n : std_logic := '0';
  signal uart_tx : std_logic;
  signal done : boolean := false;
  signal trace_reads, trace_writes : natural := 0;

  -- AXI4 (core master -> DDR model)
  signal awaddr  : std_logic_vector(31 downto 0);
  signal awlen   : std_logic_vector(7 downto 0);
  signal awsize  : std_logic_vector(2 downto 0);
  signal awburst : std_logic_vector(1 downto 0);
  signal awcache : std_logic_vector(3 downto 0);
  signal awprot  : std_logic_vector(2 downto 0);
  signal awvalid : std_logic;
  signal awready : std_logic := '0';
  signal wdata   : std_logic_vector(31 downto 0);
  signal wstrb   : std_logic_vector(3 downto 0);
  signal wlast   : std_logic;
  signal wvalid  : std_logic;
  signal wready  : std_logic := '0';
  signal bresp   : std_logic_vector(1 downto 0) := "00";
  signal bvalid  : std_logic := '0';
  signal bready  : std_logic;
  signal araddr  : std_logic_vector(31 downto 0);
  signal arlen   : std_logic_vector(7 downto 0);
  signal arsize  : std_logic_vector(2 downto 0);
  signal arburst : std_logic_vector(1 downto 0);
  signal arcache : std_logic_vector(3 downto 0);
  signal arprot  : std_logic_vector(2 downto 0);
  signal arvalid : std_logic;
  signal arready : std_logic := '0';
  signal rdata   : std_logic_vector(31 downto 0) := (others => '0');
  signal rresp   : std_logic_vector(1 downto 0) := "00";
  signal rlast   : std_logic := '0';
  signal rvalid  : std_logic := '0';
  signal rready  : std_logic;

  -- AXI4-Lite (testbench master -> control/observation slave)
  signal l_awaddr  : std_logic_vector(15 downto 0) := (others => '0');
  signal l_awvalid : std_logic := '0';
  signal l_awready : std_logic;
  signal l_wdata   : std_logic_vector(31 downto 0) := (others => '0');
  signal l_wvalid  : std_logic := '0';
  signal l_wready  : std_logic;
  signal l_bvalid  : std_logic;
  signal l_bready  : std_logic := '0';
  signal l_araddr  : std_logic_vector(15 downto 0) := (others => '0');
  signal l_arvalid : std_logic := '0';
  signal l_arready : std_logic;
  signal l_rdata   : std_logic_vector(31 downto 0);
  signal l_rvalid  : std_logic;
  signal l_rready  : std_logic := '0';
  signal l_bresp, l_rresp : std_logic_vector(1 downto 0);

  type ram_t is array(0 to RAM_WORDS - 1) of std_logic_vector(31 downto 0);
  type rdisk_t is array(0 to RDISK_WORDS - 1) of std_logic_vector(31 downto 0);

  impure function init_ram return ram_t is
    file f : text open read_mode is "rv32_flat.mem";
    variable line_v : line;
    variable word_v : std_logic_vector(31 downto 0);
    variable mem_v : ram_t := (others => x"00000000");
    variable idx : natural := 0;
    variable lfsr : unsigned(31 downto 0) := x"DEADBEEF";
  begin
    if G_GARBAGE_FILL then
      -- Initialize unused words before loading the image over the beginning.
      for i in mem_v'range loop
        lfsr := lfsr xor shift_left(lfsr, 13);
        lfsr := lfsr xor shift_right(lfsr, 17);
        lfsr := lfsr xor shift_left(lfsr, 5);
        mem_v(i) := std_logic_vector(lfsr);
      end loop;
    end if;
    while not endfile(f) loop
      readline(f, line_v);
      hread(line_v, word_v);
      if idx < RAM_WORDS then mem_v(idx) := word_v; end if;
      idx := idx + 1;
    end loop;
    return mem_v;
  end function;

  impure function init_rdisk return rdisk_t is
    file f : text;
    variable fstatus : file_open_status;
    variable line_v : line;
    variable word_v : std_logic_vector(31 downto 0);
    variable mem_v : rdisk_t := (others => x"00000000");
    variable idx : natural := 0;
  begin
    file_open(fstatus, f, "rv32_ramdisk.mem", read_mode);
    if fstatus /= open_ok then return mem_v; end if;
    while not endfile(f) loop
      readline(f, line_v);
      hread(line_v, word_v);
      if idx < RDISK_WORDS then mem_v(idx) := word_v; end if;
      idx := idx + 1;
    end loop;
    file_close(f);
    return mem_v;
  end function;

  -- ram/rdisk are PROCESS VARIABLES, not signals: a 16 Mi-word GHDL signal
  -- array carries per-element driver/event machinery and cost ~45 GB of host
  -- RSS. As variables the same backing store is a few hundred MB.
begin
  clk <= not clk after 5 ns when not done else '0';
  assert G_MARKER'length > 0 report "empty terminal marker" severity failure;

  dut : entity work.soc_top_rv32_k26_ddr
    generic map (G_CLK_FREQ => 100000000, G_BAUD_RATE => 115200,
                 G_CORE_BASE => x"80000000", G_DDR_BASE => DDR_BASE)
    port map (
      clk => clk, rst_n => rst_n, uart_tx => uart_tx,
      m_axi_hp_awaddr => awaddr, m_axi_hp_awlen => awlen,
      m_axi_hp_awsize => awsize, m_axi_hp_awburst => awburst,
      m_axi_hp_awcache => awcache, m_axi_hp_awprot => awprot,
      m_axi_hp_awvalid => awvalid, m_axi_hp_awready => awready,
      m_axi_hp_wdata => wdata, m_axi_hp_wstrb => wstrb,
      m_axi_hp_wlast => wlast, m_axi_hp_wvalid => wvalid,
      m_axi_hp_wready => wready,
      m_axi_hp_bresp => bresp, m_axi_hp_bvalid => bvalid,
      m_axi_hp_bready => bready,
      m_axi_hp_araddr => araddr, m_axi_hp_arlen => arlen,
      m_axi_hp_arsize => arsize, m_axi_hp_arburst => arburst,
      m_axi_hp_arcache => arcache, m_axi_hp_arprot => arprot,
      m_axi_hp_arvalid => arvalid, m_axi_hp_arready => arready,
      m_axi_hp_rdata => rdata, m_axi_hp_rresp => rresp,
      m_axi_hp_rlast => rlast, m_axi_hp_rvalid => rvalid,
      m_axi_hp_rready => rready,
      s_axi_ctrl_awaddr => l_awaddr, s_axi_ctrl_awprot => "000",
      s_axi_ctrl_awvalid => l_awvalid, s_axi_ctrl_awready => l_awready,
      s_axi_ctrl_wdata => l_wdata, s_axi_ctrl_wstrb => "1111",
      s_axi_ctrl_wvalid => l_wvalid, s_axi_ctrl_wready => l_wready,
      s_axi_ctrl_bresp => l_bresp, s_axi_ctrl_bvalid => l_bvalid,
      s_axi_ctrl_bready => l_bready,
      s_axi_ctrl_araddr => l_araddr, s_axi_ctrl_arprot => "000",
      s_axi_ctrl_arvalid => l_arvalid, s_axi_ctrl_arready => l_arready,
      s_axi_ctrl_rdata => l_rdata, s_axi_ctrl_rresp => l_rresp,
      s_axi_ctrl_rvalid => l_rvalid, s_axi_ctrl_rready => l_rready);

  -- ---------------------------------------------------------------------
  -- AXI4 DDR slave model with varying wait-states.
  -- ---------------------------------------------------------------------
  ddr_slave : process(clk)
    variable wait_n   : natural := 0;
    variable phase    : natural := 0;   -- 0 idle, 1 read wait, 2 write wait
    variable addr_v   : unsigned(31 downto 0);
    variable widx     : natural;
    variable is_rdisk : boolean;
    variable jitter   : natural := 1;
    variable old_w    : std_logic_vector(31 downto 0);
    variable saved_addr : unsigned(31 downto 0);
    variable ram   : ram_t := init_ram;
    variable rdisk : rdisk_t := init_rdisk;
  begin
    if rising_edge(clk) then
      if rst_n = '0' then
        arready <= '0'; rvalid <= '0'; rlast <= '0';
        awready <= '0'; wready <= '0'; bvalid <= '0';
        phase := 0; jitter := 1;
      else
        -- default deasserts for one-shot handshakes
        if rvalid = '1' and rready = '1' then rvalid <= '0'; rlast <= '0'; end if;
        if bvalid = '1' and bready = '1' then bvalid <= '0'; end if;
        arready <= '0';
        awready <= '0';
        wready  <= '0';

        case phase is
          when 0 =>
            if arvalid = '1' then
              arready <= '1';
              saved_addr := unsigned(araddr);
              jitter := (jitter mod 4) + 1;
              wait_n := jitter;
              phase := 1;
            elsif awvalid = '1' and wvalid = '1' then
              awready <= '1';
              wready  <= '1';
              saved_addr := unsigned(awaddr);
              -- capture write immediately
              addr_v := saved_addr;
              is_rdisk := addr_v >= (DDR_BASE + RDISK_OFF);
              if is_rdisk then
                widx := to_integer((addr_v - (DDR_BASE + RDISK_OFF)) / 4);
                if widx < RDISK_WORDS then
                  old_w := rdisk(widx);
                  for b in 0 to 3 loop
                    if wstrb(b) = '1' then
                      old_w(8*b+7 downto 8*b) := wdata(8*b+7 downto 8*b);
                    end if;
                  end loop;
                  rdisk(widx) := old_w;
                end if;
              else
                widx := to_integer((addr_v - DDR_BASE) / 4);
                if widx < RAM_WORDS then
                  old_w := ram(widx);
                  for b in 0 to 3 loop
                    if wstrb(b) = '1' then
                      old_w(8*b+7 downto 8*b) := wdata(8*b+7 downto 8*b);
                    end if;
                  end loop;
                  ram(widx) := old_w;
                end if;
              end if;
              jitter := (jitter mod 4) + 1;
              wait_n := jitter;
              phase := 2;
            end if;

          when 1 =>
            if wait_n > 0 then
              wait_n := wait_n - 1;
            elsif rvalid = '0' then
              addr_v := saved_addr;
              is_rdisk := addr_v >= (DDR_BASE + RDISK_OFF);
              if is_rdisk then
                widx := to_integer((addr_v - (DDR_BASE + RDISK_OFF)) / 4);
                if widx < RDISK_WORDS then rdata <= rdisk(widx);
                else rdata <= (others => '0'); end if;
              else
                widx := to_integer((addr_v - DDR_BASE) / 4);
                if widx < RAM_WORDS then rdata <= ram(widx);
                else rdata <= (others => '0'); end if;
              end if;
              rvalid <= '1';
              rlast  <= '1';
              phase  := 0;
            end if;

          when others =>
            if wait_n > 0 then
              wait_n := wait_n - 1;
            elsif bvalid = '0' then
              bvalid <= '1';
              phase  := 0;
            end if;
        end case;
      end if;
    end if;
  end process;

  -- ---------------------------------------------------------------------
  -- Observe accepted transactions independently of the DDR model's offers.
  trace : if G_TRACE_BYTES > 0 generate
    function within(addr : unsigned(31 downto 0)) return boolean is
      constant base : unsigned(31 downto 0) := to_unsigned(G_TRACE_BASE, 32);
    begin
      return addr >= base and addr - base < to_unsigned(G_TRACE_BYTES, 32);
    end function;
  begin
    process(clk)
      variable read_addr, write_addr : unsigned(31 downto 0);
      variable read_live, aw_live, w_live, wrote_bytes : boolean := false;
    begin
      if rising_edge(clk) then
        if rst_n = '0' then
          trace_reads <= 0; trace_writes <= 0;
          read_live := false; aw_live := false; w_live := false;
        else
          -- The production memory adapter issues one beat per request.
          if rvalid = '1' and rready = '1' then
            assert read_live and rlast = '1' report "unmatched DDR read response" severity failure;
            if rresp = "00" and within(read_addr) then trace_reads <= trace_reads + 1; end if;
            read_live := false;
          end if;
          if bvalid = '1' and bready = '1' then
            assert aw_live and w_live report "unmatched DDR write response" severity failure;
            if bresp = "00" and wrote_bytes and within(write_addr) then
              trace_writes <= trace_writes + 1;
            end if;
            aw_live := false; w_live := false;
          end if;
          if arvalid = '1' and arready = '1' then
            assert not read_live and arlen = x"00" report "unexpected DDR read burst" severity failure;
            read_addr := unsigned(araddr); read_live := true;
          end if;
          if awvalid = '1' and awready = '1' then
            assert not aw_live and awlen = x"00" report "unexpected DDR write burst" severity failure;
            write_addr := unsigned(awaddr); aw_live := true;
          end if;
          if wvalid = '1' and wready = '1' then
            assert not w_live and wlast = '1' report "unexpected DDR write beat" severity failure;
            wrote_bytes := wstrb /= "0000"; w_live := true;
          end if;
        end if;
      end if;
    end process;
  end generate;

  -- Control sequence: exactly what xsdb does on the board.
  -- ---------------------------------------------------------------------
  ctrl : process
    variable txt : line;
    variable rd  : std_logic_vector(31 downto 0);
    variable count, shown : natural := 0;
    variable w : std_logic_vector(31 downto 0);
    variable ch : character;
    variable byte_v : natural;
    variable stall_iters : natural := 0;
    variable last_count : natural := 0;
    -- Rolling match on the terminal marker so the run ends on SUCCESS rather
    -- than on a guessed timeout.
    variable window : string(1 to G_MARKER'length) := (others => ' ');
    variable matched : boolean := false;

    procedure flush_uart(variable record_text : inout line) is
      variable escaped : line;
    begin
      -- Only printable UART bytes reach record_text. Reserve K26_ at the
      -- beginning of the final text record for testbench checkpoints.
      if record_text /= null then
        if record_text'length >= 4 then
          if record_text.all(1 to 4) = "K26_" then
            write(escaped, string'("UART: "));
            write(escaped, record_text.all);
            deallocate(record_text);
            record_text := escaped;
          end if;
        end if;
      end if;
      writeline(output, record_text);
    end procedure;

    procedure lite_read(addr : in std_logic_vector(15 downto 0);
                        res : out std_logic_vector(31 downto 0)) is
    begin
      wait until rising_edge(clk);
      l_araddr  <= addr;
      l_arvalid <= '1';
      l_rready  <= '1';
      loop
        wait until rising_edge(clk);
        exit when l_arready = '1';
      end loop;
      l_arvalid <= '0';
      loop
        wait until rising_edge(clk);
        exit when l_rvalid = '1';
      end loop;
      res := l_rdata;
      l_rready <= '0';
    end procedure;

    procedure lite_write(addr : in std_logic_vector(15 downto 0);
                         dat : in std_logic_vector(31 downto 0)) is
    begin
      wait until rising_edge(clk);
      l_awaddr  <= addr;
      l_awvalid <= '1';
      loop
        wait until rising_edge(clk);
        exit when l_awready = '1';
      end loop;
      l_awvalid <= '0';
      l_wdata   <= dat;
      l_wvalid  <= '1';
      loop
        wait until rising_edge(clk);
        exit when l_wready = '1';
      end loop;
      l_wvalid <= '0';
      -- BVALID may already be asserted on the final W acceptance edge.
      l_bready <= '1';
      loop
        wait until rising_edge(clk);
        exit when l_bvalid = '1';
      end loop;
      l_bready <= '0';
    end procedure;
  begin
    rst_n <= '0';
    wait for 200 ns;
    wait until rising_edge(clk);
    rst_n <= '1';
    wait for 100 ns;

    -- 1. MAGIC check -- proves the PL is configured and the slave is mapped.
    lite_read(x"0024", rd);
    write(txt, string'("K26_MAGIC=0x"));
    hwrite(txt, rd);
    writeline(output, txt);
    assert rd = x"52563332"
      report "K26_MAGIC_MISMATCH: control slave not reachable" severity failure;

    -- 2. Core must still be held in reset before we release it.
    lite_read(x"001C", rd);
    write(txt, string'("K26_PRERUN_READS=0x"));
    hwrite(txt, rd);
    writeline(output, txt);
    assert rd = x"00000000"
      report "K26_CORE_RAN_BEFORE_RELEASE: reset gate is broken" severity failure;

    -- 3. DDR is loaded (by init_ram/init_rdisk here, by xsdb on the board);
    --    release the core.
    lite_write(x"0000", x"00000001");
    write(txt, string'("K26_CORE_RELEASED"));
    writeline(output, txt);

    -- 4. Poll the transcript over AXI-Lite exactly as the board flow does.
    loop
      lite_read(x"0004", rd);
      count := to_integer(unsigned(rd));
      while shown < count loop
        lite_read(std_logic_vector(to_unsigned(16#8000# + (shown / 4) * 4, 16)), w);
        byte_v := to_integer(unsigned(w(8 * (shown mod 4) + 7 downto 8 * (shown mod 4))));
        ch := character'val(byte_v);
        if byte_v = 10 then
          flush_uart(txt);
        elsif byte_v >= 32 and byte_v < 127 then
          write(txt, ch);
        end if;
        window := window(2 to window'length) & ch;
        if shown + 1 >= G_MARKER'length and window = G_MARKER then matched := true; end if;
        shown := shown + 1;
      end loop;

      exit when matched;

      if count = last_count then
        stall_iters := stall_iters + 1;
      else
        stall_iters := 0;
        last_count := count;
      end if;
      exit when stall_iters > 2000000;
      exit when count >= 16384;
    end loop;

    if txt /= null and txt'length > 0 then flush_uart(txt); end if;
    if matched then
      write(txt, string'("K26_MARKER_SEEN"));
      writeline(output, txt);
      if G_MARKER = "TEST PASSED" then
        write(txt, string'("K26_MARKER_TEST_PASSED_SEEN"));
        writeline(output, txt);
      end if;
    else
      write(txt, string'("K26_MARKER_NOT_SEEN"));
      writeline(output, txt);
    end if;

    lite_read(x"0008", rd);
    write(txt, string'("K26_FINAL_PC=0x")); hwrite(txt, rd); writeline(output, txt);
    lite_read(x"001C", rd);
    write(txt, string'("K26_AXI_READS=0x")); hwrite(txt, rd); writeline(output, txt);
    lite_read(x"0020", rd);
    write(txt, string'("K26_AXI_WRITES=0x")); hwrite(txt, rd); writeline(output, txt);
    write(txt, string'("K26_UART_BYTES=")); write(txt, count); writeline(output, txt);
    write(txt, string'("K26_TRACE_READS=")); write(txt, trace_reads); writeline(output, txt);
    write(txt, string'("K26_TRACE_WRITES=")); write(txt, trace_writes); writeline(output, txt);
    write(txt, string'("K26_DDR_TB_DONE"));
    writeline(output, txt);
    done <= true;
    wait for 100 ns;
    stop(0);
  end process;
end architecture sim;
