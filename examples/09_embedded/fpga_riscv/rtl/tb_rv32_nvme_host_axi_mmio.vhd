library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_rv32_nvme_host_axi_mmio is
  generic (
    SWEEP_OPCODES : boolean := false;
    AXI_FAULTS : boolean := false;
    SECOND_OPCODE : natural range 0 to 255 := 16#06#;
    AXI_BACKPRESSURE : boolean := false;
    IO_IRQ : boolean := false;
    BOTH_CQ_IRQ : boolean := false;
    ACK_IO_FIRST : boolean := true
  );
end entity tb_rv32_nvme_host_axi_mmio;

architecture sim of tb_rv32_nvme_host_axi_mmio is
  signal clk, resetn : std_logic := '0';
  signal awaddr, araddr : std_logic_vector(31 downto 0) := (others => '0');
  signal awprot, arprot : std_logic_vector(2 downto 0) := (others => '0');
  signal awvalid, awready, wvalid, wready, bvalid, bready : std_logic := '0';
  signal wdata, rdata : std_logic_vector(31 downto 0) := (others => '0');
  signal wstrb : std_logic_vector(3 downto 0) := (others => '0');
  signal bresp, rresp : std_logic_vector(1 downto 0);
  signal arvalid, arready, rvalid, rready : std_logic := '0';
  signal dma_awaddr, dma_araddr, dma_wdata, dma_rdata : std_logic_vector(31 downto 0);
  signal dma_awlen, dma_arlen : std_logic_vector(7 downto 0);
  signal dma_awsize, dma_arsize : std_logic_vector(2 downto 0);
  signal dma_awburst, dma_arburst : std_logic_vector(1 downto 0);
  signal dma_awcache, dma_arcache : std_logic_vector(3 downto 0);
  signal dma_awprot, dma_arprot : std_logic_vector(2 downto 0);
  signal dma_awvalid, dma_awready, dma_wvalid, dma_wready, dma_wlast : std_logic := '0';
  signal dma_wstrb : std_logic_vector(3 downto 0);
  signal dma_bresp, dma_rresp : std_logic_vector(1 downto 0);
  type fault_t is (NO_FAULT, READ_SLVERR, READ_WITHOUT_LAST, WRITE_SLVERR);
  signal fault : fault_t := NO_FAULT;
  signal read_responses, write_responses : natural := 0;
  signal accepted_aw, accepted_w : natural := 0;
  signal recovering : boolean := false;
  signal recovery_result : std_logic_vector(31 downto 0);
  signal recovery_aw_start, recovery_w_start : natural := 0;
  signal dma_bvalid, dma_bready, dma_arvalid, dma_arready, dma_rlast, dma_rvalid, dma_rready : std_logic := '0';
  signal irq : std_logic;
  signal fw_valid, fw_write, fw_ready : std_logic := '0';
  signal fw_addr : std_logic_vector(7 downto 0) := (others => '0');
  signal fw_wdata, fw_rdata : std_logic_vector(31 downto 0) := (others => '0');
  signal fw_wstrb : std_logic_vector(3 downto 0) := (others => '0');

  type mem_t is array (0 to 16383) of std_logic_vector(31 downto 0);
  -- Vary the opaque SQE opcode without changing its CID or completion model.
  constant SECOND_SQE_DW0 : std_logic_vector(31 downto 0) :=
    x"567800" & std_logic_vector(to_unsigned(SECOND_OPCODE, 8));
  type addresses_t is array (0 to 2) of natural;
  constant IRQ_SQ_BASES : addresses_t := (16#1000#, 16#1040#, 16#3000#);
  constant IRQ_CQ_BASES : addresses_t := (16#2000#, 16#2010#, 16#4000#);
  constant IO_SQE_DW0 : std_logic_vector(31 downto 0) := x"67890002";
  constant IO_RESULT : std_logic_vector(31 downto 0) := x"382924A7";

  function initial_memory return mem_t is
    variable image : mem_t := (1024 => x"12340006", 1040 => SECOND_SQE_DW0, others => (others => '0'));
  begin
    if IO_IRQ then
      image(1024) := x"12340005"; -- Create I/O CQ.
      image(1030) := x"00004000";
      image(1034) := x"00010001"; -- Depth two, QID 1.
      image(1035) := x"00000001"; -- Physically contiguous.
      image(1040) := x"56780001"; -- Create I/O SQ.
      image(1046) := x"00003000";
      image(1050) := x"00010001";
      image(1051) := x"00010001"; -- CQID 1, physically contiguous.
      image(3072) := IO_SQE_DW0;
    end if;
    return image;
  end function;

  signal mem : mem_t := initial_memory;
  signal expect_irq_low : boolean := false;
  signal sweep_dw0 : std_logic_vector(31 downto 0) := (others => '0');
  signal sweep_sq_base : natural := 4096;
  signal rd_pending, wr_pending, bvalid_mem : std_logic := '0';
  signal rd_addr_q, wr_addr_q, wr_data_q : unsigned(31 downto 0) := (others => '0');
  signal dma_reads, dma_writes : natural := 0;

  procedure host_write(signal c : inout std_logic; signal wc : out std_logic; signal a : out std_logic_vector(31 downto 0);
                       signal d : out std_logic_vector(31 downto 0); signal s : out std_logic_vector(3 downto 0);
                       signal ready : in std_logic; signal bv : in std_logic; signal br : out std_logic;
                       constant addr_v, data_v : std_logic_vector(31 downto 0)) is
  begin
    a <= addr_v; d <= data_v; s <= "1111"; c <= '1';
    wc <= '1';
    wait until rising_edge(clk);
    while ready = '0' loop wait until rising_edge(clk); end loop;
    c <= '0'; wc <= '0';
    while bv = '0' loop wait until rising_edge(clk); end loop;
    br <= '1'; wait until rising_edge(clk); br <= '0';
  end procedure;

  procedure host_read(signal c : out std_logic; signal a : out std_logic_vector(31 downto 0);
                      signal ready : in std_logic; signal rv : in std_logic; signal rr : out std_logic;
                      signal d : in std_logic_vector(31 downto 0); constant addr_v : std_logic_vector(31 downto 0);
                      variable value : out std_logic_vector(31 downto 0)) is
  begin
    a <= addr_v; c <= '1'; wait until rising_edge(clk);
    while ready = '0' loop wait until rising_edge(clk); end loop;
    c <= '0';
    while rv = '0' loop wait until rising_edge(clk); end loop;
    value := d; rr <= '1'; wait until rising_edge(clk); rr <= '0';
  end procedure;

  procedure fw_write_tx(signal valid : out std_logic; signal wr : out std_logic; signal a : out std_logic_vector(7 downto 0);
                      signal d : out std_logic_vector(31 downto 0); signal s : out std_logic_vector(3 downto 0);
                      signal ready : in std_logic; constant addr_v : std_logic_vector(7 downto 0);
                      constant data_v : std_logic_vector(31 downto 0)) is
  begin
    wr <= '1'; a <= addr_v; d <= data_v; s <= "1111"; valid <= '1'; wait until rising_edge(clk);
    while ready = '0' loop wait until rising_edge(clk); end loop;
    valid <= '0'; wr <= '0';
  end procedure;

  procedure fw_read(signal valid : out std_logic; signal wr : out std_logic; signal a : out std_logic_vector(7 downto 0);
                     signal ready : in std_logic; signal d : in std_logic_vector(31 downto 0);
                     constant addr_v : std_logic_vector(7 downto 0); variable value : out std_logic_vector(31 downto 0)) is
  begin
    wr <= '0'; a <= addr_v; valid <= '1'; wait until rising_edge(clk);
    while ready = '0' loop wait until rising_edge(clk); end loop;
    value := d; valid <= '0';
  end procedure;
begin
  clk <= not clk after 5 ns;
  -- Only the opt-in driver supplies READY in the backpressure run.
  dma_awready <= '1' when not AXI_BACKPRESSURE else 'Z';
  dma_wready <= '1' when not AXI_BACKPRESSURE else 'Z';
  dma_arready <= '1' when not AXI_BACKPRESSURE else 'Z';

  assert not ((SWEEP_OPCODES and AXI_FAULTS) or (AXI_BACKPRESSURE and (SWEEP_OPCODES or AXI_FAULTS)))
    report "select one opt-in test" severity failure;
  dma_rresp <= "10" when fault = READ_SLVERR else "00";
  dma_bresp <= "10" when fault = WRITE_SLVERR else "00";

  dut : entity work.rv32_nvme_axi
    port map (
      clk => clk, resetn => resetn,
      s_axi_awaddr => awaddr, s_axi_awprot => awprot, s_axi_awvalid => awvalid, s_axi_awready => awready,
      s_axi_wdata => wdata, s_axi_wstrb => wstrb, s_axi_wvalid => wvalid, s_axi_wready => wready,
      s_axi_bresp => bresp, s_axi_bvalid => bvalid, s_axi_bready => bready,
      s_axi_araddr => araddr, s_axi_arprot => arprot, s_axi_arvalid => arvalid, s_axi_arready => arready,
      s_axi_rdata => rdata, s_axi_rresp => rresp, s_axi_rvalid => rvalid, s_axi_rready => rready,
      m_axi_awaddr => dma_awaddr, m_axi_awlen => dma_awlen, m_axi_awsize => dma_awsize, m_axi_awburst => dma_awburst,
      m_axi_awcache => dma_awcache, m_axi_awprot => dma_awprot, m_axi_awvalid => dma_awvalid, m_axi_awready => dma_awready,
      m_axi_wdata => dma_wdata, m_axi_wstrb => dma_wstrb, m_axi_wlast => dma_wlast, m_axi_wvalid => dma_wvalid, m_axi_wready => dma_wready,
      m_axi_bresp => dma_bresp, m_axi_bvalid => dma_bvalid, m_axi_bready => dma_bready,
      m_axi_araddr => dma_araddr, m_axi_arlen => dma_arlen, m_axi_arsize => dma_arsize, m_axi_arburst => dma_arburst,
      m_axi_arcache => dma_arcache, m_axi_arprot => dma_arprot, m_axi_arvalid => dma_arvalid, m_axi_arready => dma_arready,
      m_axi_rdata => dma_rdata, m_axi_rresp => dma_rresp, m_axi_rlast => dma_rlast, m_axi_rvalid => dma_rvalid, m_axi_rready => dma_rready,
      irq_o => irq,
      fw_valid_i => fw_valid, fw_write_i => fw_write, fw_addr_i => fw_addr, fw_wdata_i => fw_wdata,
      fw_wstrb_i => fw_wstrb, fw_ready_o => fw_ready, fw_rdata_o => fw_rdata);

  -- Host memory model.  It is intentionally AXI-facing: the test only passes
  -- when the endpoint emits real read addresses and write transactions.
  memory_model : process(clk)
    variable index : integer;
    variable have_aw, have_w : boolean := false;
    variable buffered_address, buffered_data : unsigned(31 downto 0);
  begin
    if rising_edge(clk) then
      if (AXI_FAULTS or IO_IRQ) and resetn = '1' then
        if dma_rvalid = '1' and dma_rready = '1' then read_responses <= read_responses + 1; end if;
        if dma_bvalid = '1' and dma_bready = '1' then write_responses <= write_responses + 1; end if;
        if dma_awvalid = '1' and dma_awready = '1' then
          if recovering then
            assert accepted_aw < recovery_aw_start + 4 and
                   dma_awaddr = std_logic_vector(to_unsigned(8192 + 4 * (accepted_aw - recovery_aw_start), 32))
              report "post-reset completion address mismatch" severity failure;
          end if;
          accepted_aw <= accepted_aw + 1;
        end if;
        if dma_wvalid = '1' and dma_wready = '1' then
          if recovering then
            assert dma_wstrb = "1111" and dma_wlast = '1'
              report "post-reset completion write shape mismatch" severity failure;
            case accepted_w - recovery_w_start is
              when 0 => assert dma_wdata = recovery_result report "post-reset result beat mismatch" severity failure;
              when 1 => assert dma_wdata = x"00000000" report "post-reset reserved beat mismatch" severity failure;
              when 2 => assert dma_wdata = x"00000001" report "post-reset SQHD/SQID beat mismatch" severity failure;
              when 3 => assert dma_wdata = x"00011234" report "post-reset CID/phase beat mismatch" severity failure;
              when others => assert false report "extra post-reset DMA write data" severity failure;
            end case;
          end if;
          accepted_w <= accepted_w + 1;
        end if;
        if fault /= NO_FAULT then
          assert irq = '0' report "fault raised completion IRQ" severity failure;
        end if;
        if fault = READ_SLVERR or fault = READ_WITHOUT_LAST then
          assert fw_addr = x"00" and fw_rdata(0) = '0'
            report "failed fetch admitted to mailbox" severity failure;
        end if;
      end if;
      if IO_IRQ and resetn = '1' then
        if expect_irq_low then
          assert irq = '0' report "masked or unconfigured queue raised IRQ" severity failure;
        end if;
        assert (dma_awvalid and dma_awready) = (dma_wvalid and dma_wready)
          report "I/O IRQ: unpaired completion address/data" severity failure;
        if dma_awvalid = '1' and dma_awready = '1' then
          assert dma_wstrb = "1111" and dma_wlast = '1' and dma_awsize = "010" and dma_awlen = x"00"
            report "I/O IRQ: invalid CQE write shape" severity failure;
          assert dma_writes < 12 report "I/O IRQ: extra completion write" severity failure;
          assert dma_awaddr = std_logic_vector(to_unsigned(
                    IRQ_CQ_BASES(dma_writes / 4) + 4 * (dma_writes mod 4), 32))
            report "I/O IRQ: wrong accepted CQE address" severity failure;
        end if;
      end if;
      dma_rvalid <= '0';
      if dma_arvalid = '1' and dma_arready = '1' then
        if SWEEP_OPCODES then
          assert dma_araddr = std_logic_vector(to_unsigned(sweep_sq_base + 4 * (dma_reads mod 16), 32))
            report "wrong accepted admin SQ slot or fetch beat address" severity failure;
        elsif AXI_BACKPRESSURE then
          assert dma_reads < 32 and dma_araddr = std_logic_vector(to_unsigned(4096 + 4 * dma_reads, 32)) and
                 dma_arlen = x"00" and dma_arsize = "010"
            report "backpressure: missing, extra, or incorrect SQ fetch" severity failure;
        elsif IO_IRQ then
          assert dma_reads < 48 report "I/O IRQ: extra submission fetch" severity failure;
          assert dma_arlen = x"00" and dma_arsize = "010" and
                 dma_araddr = std_logic_vector(to_unsigned(
                   IRQ_SQ_BASES(dma_reads / 16) + 4 * (dma_reads mod 16), 32))
            report "I/O IRQ: wrong accepted SQE address or read shape" severity failure;
        end if;
        rd_addr_q <= unsigned(dma_araddr); rd_pending <= '1'; dma_reads <= dma_reads + 1;
      elsif rd_pending = '1' then
        index := to_integer(rd_addr_q(15 downto 2));
        if SWEEP_OPCODES and (index = 1024 or index = 1040) then
          dma_rdata <= sweep_dw0;
        else
          dma_rdata <= mem(index);
        end if;
        dma_rvalid <= '1';
        if fault = READ_WITHOUT_LAST then dma_rlast <= '0'; else dma_rlast <= '1'; end if;
        rd_pending <= '0';
      end if;
      if AXI_BACKPRESSURE then
        -- AW and W may be accepted on different cycles and in either order.
        if dma_awvalid = '1' and dma_awready = '1' then
          assert not have_aw and accepted_aw < 8 and dma_awlen = x"00" and dma_awsize = "010" and
                 dma_awaddr = std_logic_vector(to_unsigned(8192 + 4 * accepted_aw, 32))
            report "backpressure: extra or incorrect completion address" severity failure;
          assert have_w = (accepted_aw mod 2 = 1)
            report "backpressure: incorrect AW acceptance order" severity failure;
          have_aw := true;
          buffered_address := unsigned(dma_awaddr);
          accepted_aw <= accepted_aw + 1;
        end if;
        if dma_wvalid = '1' and dma_wready = '1' then
          assert not have_w and accepted_w < 8 and dma_wstrb = "1111" and dma_wlast = '1'
            report "backpressure: extra or incorrect completion data beat" severity failure;
          assert have_aw = (accepted_w mod 2 = 0)
            report "backpressure: incorrect W acceptance order" severity failure;
          have_w := true;
          buffered_data := unsigned(dma_wdata);
          accepted_w <= accepted_w + 1;
        end if;
        if have_aw and have_w then
          wr_addr_q <= buffered_address; wr_data_q <= buffered_data;
          wr_pending <= '1'; dma_writes <= dma_writes + 1;
          have_aw := false; have_w := false;
        end if;
      elsif dma_awvalid = '1' and dma_wvalid = '1' and dma_awready = '1' and dma_wready = '1' then
        wr_addr_q <= unsigned(dma_awaddr); wr_data_q <= unsigned(dma_wdata); wr_pending <= '1'; dma_writes <= dma_writes + 1;
      end if;
      dma_bvalid <= bvalid_mem;
      if wr_pending = '1' then
        index := to_integer(wr_addr_q(15 downto 2)); mem(index) <= std_logic_vector(wr_data_q); wr_pending <= '0'; bvalid_mem <= '1';
      elsif bvalid_mem = '1' and dma_bready = '1' then bvalid_mem <= '0'; end if;
    end if;
  end process;

  backpressure : if AXI_BACKPRESSURE generate
    signal phase : natural range 0 to 3 := 0;
  begin
    dma_arready <= '1' when phase = 3 else '0';
    dma_awready <= '1' when phase = 1 and (dma_writes mod 2 = 0 or accepted_w > dma_writes) else '0';
    dma_wready <= '1' when phase = 3 and (dma_writes mod 2 = 1 or accepted_aw > dma_writes) else '0';

    monitor : process(clk)
      variable ar_held, aw_held, w_held : boolean := false;
      variable ar_payload, aw_payload : std_logic_vector(51 downto 0);
      variable w_payload : std_logic_vector(36 downto 0);
      variable ar_stalls, aw_stalls, w_stalls, reads, writes : natural := 0;
      variable was_running, finished : boolean := false;

      procedure check_request(channel : string; valid, ready : std_logic; payload : std_logic_vector;
                              variable held : inout boolean; variable previous : inout std_logic_vector;
                              variable stalls : inout natural) is
      begin
        if held then
          assert valid = '1' and payload = previous
            report "backpressure: " & channel & " request changed before acceptance" severity failure;
        end if;
        held := valid = '1' and ready = '0';
        if held then
          previous := payload;
          stalls := stalls + 1;
        end if;
      end procedure;
    begin
      if rising_edge(clk) then
        phase <= (phase + 1) mod 4;
        if resetn = '1' and not finished then
          was_running := true;
          check_request("AR", dma_arvalid, dma_arready,
                        dma_araddr & dma_arlen & dma_arsize & dma_arburst & dma_arcache & dma_arprot,
                        ar_held, ar_payload, ar_stalls);
          check_request("AW", dma_awvalid, dma_awready,
                        dma_awaddr & dma_awlen & dma_awsize & dma_awburst & dma_awcache & dma_awprot,
                        aw_held, aw_payload, aw_stalls);
          check_request("W", dma_wvalid, dma_wready, dma_wdata & dma_wstrb & dma_wlast,
                        w_held, w_payload, w_stalls);
          if dma_rvalid = '1' and dma_rready = '1' then reads := reads + 1; end if;
          if dma_bvalid = '1' and dma_bready = '1' then writes := writes + 1; end if;
        elsif was_running and not finished then
          assert not (ar_held or aw_held or w_held) and irq = '0'
            report "backpressure: unfinished request or IRQ at reset" severity failure;
          assert dma_reads = 32 and reads = 32 and accepted_aw = 8 and accepted_w = 8 and
                 dma_writes = 8 and writes = 8
            report "backpressure: wrong accepted DMA count" severity failure;
          assert ar_stalls > 0 and aw_stalls > 0 and w_stalls > 0
            report "backpressure: every request channel must stall" severity failure;
          report "RV32_NVME_AXI_BACKPRESSURE_PASS ar=32 r=32 aw=8 w=8 b=8" &
                 " ar_stalls=" & natural'image(ar_stalls) & " aw_stalls=" & natural'image(aw_stalls) &
                 " w_stalls=" & natural'image(w_stalls) severity note;
          finished := true;
        end if;
      end if;
    end process;
  end generate;

  test : process
    variable value, dw0, result, next_head, expected_cqe : std_logic_vector(31 downto 0);
    variable slot, cqe_base, reads_before, writes_before : natural;
    variable read_responses_before, write_responses_before : natural;
    variable accepted_aw_before, accepted_w_before : natural;

    procedure write_admin(addr_v, data_v : std_logic_vector(31 downto 0)) is
    begin
      host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, addr_v, data_v);
    end procedure;

    procedure restart_admin is
    begin
      resetn <= '0'; wait for 30 ns; resetn <= '1'; wait until rising_edge(clk);
      write_admin(x"00000024", x"00030003");
      write_admin(x"00000028", x"00001000");
      write_admin(x"00000030", x"00002000");
      write_admin(x"00000014", x"00460001");
      host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
      assert value(1 downto 0) = "01" and irq = '0'
        report "reset did not clear fault and restore RDY" severity failure;
    end procedure;

    procedure wait_for_mailbox is
    begin
      for poll in 0 to 200 loop
        fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
        exit when value(0) = '1';
      end loop;
      assert value(0) = '1' report "expected mailbox was not admitted" severity failure;
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"08", value);
      assert value = x"12340006" report "fault-test mailbox word mismatch" severity failure;
    end procedure;

    procedure post_completion(result_v : std_logic_vector(31 downto 0)) is
    begin
      fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"48", result_v);
      fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"4C", x"00000000");
      fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"50", x"00000001");
    end procedure;

    procedure snapshot_activity is
    begin
      reads_before := dma_reads;
      writes_before := dma_writes;
      read_responses_before := read_responses;
      write_responses_before := write_responses;
      accepted_aw_before := accepted_aw;
      accepted_w_before := accepted_w;
    end procedure;

    procedure expect_activity(reads, writes : natural) is
    begin
      assert dma_reads = reads_before + reads and read_responses = read_responses_before + reads
        report "wrong issued or accepted read count" severity failure;
      assert dma_writes = writes_before + writes and write_responses = write_responses_before + writes and
             accepted_aw = accepted_aw_before + writes and accepted_w = accepted_w_before + writes
        report "wrong issued or accepted write count" severity failure;
    end procedure;

    procedure irq_command(sq_doorbell, tail, expected_qid, expected_dw0, result_v, sqh_qid, cid_phase :
                          std_logic_vector(31 downto 0); completion_base : natural) is
    begin
      snapshot_activity;
      write_admin(sq_doorbell, tail);
      for poll in 0 to 200 loop
        fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
        exit when value(0) = '1';
      end loop;
      assert value(0) = '1' report "I/O IRQ: mailbox did not admit SQE" severity failure;
      expect_activity(16, 0);
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"04", value);
      assert value = expected_qid report "I/O IRQ: mailbox QID mismatch" severity failure;
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"08", value);
      assert value = expected_dw0 report "I/O IRQ: mailbox DW0 mismatch" severity failure;
      post_completion(result_v);
      for poll in 0 to 100 loop
        wait until rising_edge(clk);
        exit when write_responses = write_responses_before + 4;
      end loop;
      expect_activity(16, 4);
      assert mem(completion_base) = result_v and mem(completion_base + 1) = x"00000000" and
             mem(completion_base + 2) = sqh_qid and mem(completion_base + 3) = cid_phase
        report "I/O IRQ: CQE result, SQHD/QID or CID/phase mismatch" severity failure;
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
      assert value(0) = '0' report "I/O IRQ: stale mailbox after completion" severity failure;
    end procedure;
  begin
    wait for 40 ns; resetn <= '1'; wait until rising_edge(clk);
    host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"00000000", value);
    assert value = x"0001000F" report "CAP mismatch" severity failure;
    host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"00000008", value);
    assert value = x"00010300" report "VS mismatch" severity failure;
    if SWEEP_OPCODES then
      host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000024", x"00010001");
    else
      host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000024", x"00030003");
    end if;
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000028", x"00001000");
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000030", x"00002000");
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000014", x"00460001");
    host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
    assert value(0) = '1' and value(1) = '0' report "valid CC did not become ready" severity failure;
    if IO_IRQ then
      snapshot_activity;
      expect_irq_low <= true;
      write_admin(x"00001008", x"00000001");
      for poll in 0 to 31 loop
        fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
        assert value(0) = '0' report "unconfigured I/O queue admitted a mailbox" severity failure;
      end loop;
      host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
      assert value(1 downto 0) = "11" and irq = '0'
        report "unconfigured I/O queue did not latch CFS or raised IRQ" severity failure;
      expect_activity(0, 0);
      report "RV32_NVME_IO_IRQ_UNCREATED_PASS" severity note;
      restart_admin;
      expect_irq_low <= false;

      irq_command(x"00001000", x"00000001", x"00000000", x"12340005",
                  x"12340501", x"00000001", x"00011234", 2048);
      assert irq = '1' report "Create I/O CQ did not raise admin IRQ" severity failure;
      write_admin(x"00001004", x"00000001");
      assert irq = '0' report "Create I/O CQ admin acknowledgement did not clear IRQ" severity failure;
      irq_command(x"00001000", x"00000002", x"00000000", x"56780001",
                  x"56780102", x"00000002", x"00015678", 2052);
      assert irq = '1' report "Create I/O SQ did not raise admin IRQ" severity failure;
      if not BOTH_CQ_IRQ then
        write_admin(x"00001004", x"00000002");
        assert irq = '0' report "Create I/O SQ admin acknowledgement did not clear IRQ" severity failure;
      end if;
      expect_activity(16, 4);

      write_admin(x"0000000C", x"00000001");
      expect_irq_low <= true;
      irq_command(x"00001008", x"00000001", x"00000001", IO_SQE_DW0, IO_RESULT,
                  x"00010001", x"00016789", 4096);
      assert irq = '0' report "masked I/O completion raised IRQ" severity failure;
      report "RV32_NVME_IO_IRQ_MASKED_PASS qid=1 ar=16 r=16 aw=4 w=4 b=4" severity note;
      expect_irq_low <= false;
      write_admin(x"00000010", x"00000001");
      assert irq = '1' report "INTMC did not reveal the pending I/O IRQ" severity failure;
      if BOTH_CQ_IRQ then
        if ACK_IO_FIRST then
          write_admin(x"0000100C", x"00000001");
          assert irq = '1' report "I/O acknowledgement cleared pending admin IRQ" severity failure;
          report "RV32_NVME_BOTH_CQ_IRQ_OTHER_PENDING_PASS first=io" severity note;
          write_admin(x"00001004", x"00000002");
        else
          write_admin(x"00001004", x"00000002");
          assert irq = '1' report "admin acknowledgement cleared pending I/O IRQ" severity failure;
          report "RV32_NVME_BOTH_CQ_IRQ_OTHER_PENDING_PASS first=admin" severity note;
          write_admin(x"0000100C", x"00000001");
        end if;
        assert irq = '0' report "final CQ acknowledgement did not clear IRQ" severity failure;
      else
        write_admin(x"00001004", x"00000002");
        assert irq = '1' report "unchanged admin head cleared pending I/O IRQ" severity failure;
        write_admin(x"0000100C", x"00000001");
        assert irq = '0' report "I/O CQ head did not clear IRQ" severity failure;
      end if;
      expect_irq_low <= true;
      for poll in 0 to 31 loop wait until rising_edge(clk); end loop;
      host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
      assert value(1 downto 0) = "01" and irq = '0'
        report "I/O queue IRQ reasserted or controller faulted after acknowledgement" severity failure;
      expect_activity(16, 4);
      if BOTH_CQ_IRQ then
        report "RV32_NVME_BOTH_CQ_IRQ_PASS commands=3 ar=48 r=48 aw=12 w=12 b=12" severity note;
      else
        report "RV32_NVME_IO_IRQ_PASS commands=3 ar=48 r=48 aw=12 w=12 b=12" severity note;
      end if;
      std.env.stop;
      wait;
    end if;
    if AXI_FAULTS then
      for injected in READ_SLVERR to WRITE_SLVERR loop
        snapshot_activity;
        fw_addr <= x"00";
        fault <= injected;
        write_admin(x"00001000", x"00000001");
        if injected = WRITE_SLVERR then
          wait_for_mailbox;
          post_completion(x"AF00AF00");
        end if;
        for poll in 0 to 40 loop
          host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
          exit when value(1) = '1';
        end loop;
        assert value(1) = '1' report "AXI response fault did not set CSTS.CFS" severity failure;
        -- Check abort rather than just the first cycle with CFS set.
        for settle in 1 to 12 loop wait until rising_edge(clk); end loop;
        host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
        assert value(1) = '1' report "CSTS.CFS cleared before reset" severity failure;
        if injected = WRITE_SLVERR then expect_activity(16, 1); else expect_activity(1, 0); end if;
        fault <= NO_FAULT;
        restart_admin;
        snapshot_activity;
        result := x"AF00AF" & std_logic_vector(to_unsigned(fault_t'pos(injected), 8));
        recovery_result <= result;
        recovery_aw_start <= accepted_aw;
        recovery_w_start <= accepted_w;
        recovering <= true;
        write_admin(x"00001000", x"00000001");
        wait_for_mailbox;
        post_completion(result);
        for poll in 0 to 200 loop wait until rising_edge(clk); exit when irq = '1'; end loop;
        assert irq = '1' report "post-reset completion did not raise IRQ" severity failure;
        expect_activity(16, 4);
        assert mem(2048) = result and mem(2049) = x"00000000" and
               mem(2050) = x"00000001" and mem(2051) = x"00011234"
          report "post-reset completion contents mismatch" severity failure;
        write_admin(x"00001004", x"00000001");
        assert irq = '0' report "post-reset CQ head did not clear IRQ" severity failure;
        host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
        assert value(1 downto 0) = "01" report "clean command altered CSTS" severity failure;
        for settle in 1 to 12 loop wait until rising_edge(clk); end loop;
        assert irq = '0' report "IRQ reasserted after recovery CQ acknowledgement" severity failure;
        expect_activity(16, 4);
        recovering <= false;
        report "RV32_NVME_AXI_FAULT_PASS case=" & fault_t'image(injected) severity note;
        if injected /= WRITE_SLVERR then restart_admin; end if;
      end loop;
      report "RV32_NVME_AXI_FAULTS_PASS cases=3" severity note;
      std.env.stop;
      wait;
    end if;
    if SWEEP_OPCODES then
      for opcode in 0 to 255 loop
        slot := opcode mod 2;
        cqe_base := 2048 + 4 * slot;
        next_head := std_logic_vector(to_unsigned(1 - slot, 32));
        dw0 := std_logic_vector(to_unsigned(16#5000# + opcode, 16)) &
               x"00" & std_logic_vector(to_unsigned(opcode, 8));
        result := x"A5A500" & std_logic_vector(to_unsigned(opcode, 8));
        expected_cqe := x"0000" & dw0(31 downto 16);
        if (opcode / 2) mod 2 = 0 then expected_cqe(16) := '1'; end if;
        sweep_dw0 <= dw0;
        sweep_sq_base <= 4096 + 64 * slot;
        reads_before := dma_reads;
        writes_before := dma_writes;
        assert irq = '0' report "stale completion IRQ" severity failure;
        host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00001000", next_head);
        for poll in 0 to 200 loop
          fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
          exit when value(0) = '1';
        end loop;
        assert value(0) = '1' and dma_reads = reads_before + 16
          report "admin SQE fetch incomplete or extra AXI read" severity failure;
        fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"08", value);
        assert value = dw0 report "opcode/CID mailbox mismatch" severity failure;
        -- Keep the I/O queue selector ineligible, including admin opcodes 01 and 05.
        fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"30", value);
        assert value = x"00000000" report "unexpected queue-configuration selector" severity failure;
        fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"48", result);
        fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"4C", x"00000000");
        fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"50", x"00000001");
        for poll in 0 to 200 loop
          wait until rising_edge(clk);
          exit when irq = '1';
        end loop;
        assert irq = '1' and dma_writes = writes_before + 4
          report "missing IRQ or wrong completion AXI write count" severity failure;
        assert mem(cqe_base) = result and mem(cqe_base + 1) = x"00000000"
          report "completion payload mismatch" severity failure;
        assert mem(cqe_base + 2) = next_head and mem(cqe_base + 3) = expected_cqe
          report "completion SQHD/SQID/CID/phase mismatch" severity failure;
        host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00001004", next_head);
        assert irq = '0' report "CQ head did not clear IRQ" severity failure;
        report "RV32_NVME_OPCODE_TRANSPORT opcode=" & integer'image(opcode) &
               " dw0=" & to_hstring(dw0) severity note;
      end loop;
      report "RV32_NVME_OPCODE_SWEEP_PASS cases=256" severity note;
      std.env.stop;
      wait;
    end if;

    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00001000", x"00000002");
    for i in 0 to 200 loop
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
      exit when value(0) = '1';
    end loop;
    assert value(0) = '1' report "firmware mailbox did not receive SQE" severity failure;
    fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"08", value);
    assert value = x"12340006" report "SQE DMA fetch mismatch" severity failure;
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"48", x"AABBCCDD");
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"4C", x"00000000");
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"50", x"00000001");
    for i in 0 to 200 loop wait until rising_edge(clk); exit when irq = '1'; end loop;
    assert irq = '1' report "completion IRQ not raised" severity failure;
    assert mem(2048) = x"AABBCCDD" report "CQE result DMA mismatch" severity failure;
    assert mem(2050) = x"00000001" report "CQE SQHD/SQID mismatch" severity failure;
    assert mem(2051) = x"00011234" report "CQE CID/phase mismatch" severity failure;
    for i in 0 to 200 loop
      fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"00", value);
      exit when value(0) = '1';
    end loop;
    assert value(0) = '1' report "second posted SQE was stranded" severity failure;
    fw_read(fw_valid, fw_write, fw_addr, fw_ready, fw_rdata, x"08", value);
    assert value = SECOND_SQE_DW0 report "second SQE DMA fetch mismatch" severity failure;
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"48", x"11223344");
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"4C", x"00000000");
    fw_write_tx(fw_valid, fw_write, fw_addr, fw_wdata, fw_wstrb, fw_ready, x"50", x"00000001");
    for i in 0 to 200 loop wait until rising_edge(clk); exit when dma_writes >= 8; end loop;
    for i in 0 to 3 loop wait until rising_edge(clk); end loop;
    assert mem(2052) = x"11223344" report "second CQE result mismatch" severity failure;
    assert mem(2054) = x"00000002" report "second CQE SQHD/SQID mismatch" severity failure;
    assert mem(2055) = x"00015678" report "second CQE CID/phase mismatch" severity failure;
    if AXI_BACKPRESSURE then
      assert irq = '1' report "backpressure: second completion IRQ not raised" severity failure;
      assert mem(2049) = x"00000000" and mem(2053) = x"00000000"
        report "backpressure: incorrect reserved completion word" severity failure;
    end if;
    assert dma_reads >= 32 and dma_writes >= 8 report "multi-command AXI DMA activity was not observed" severity failure;
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00001004", x"00000002");
    assert irq = '0' report "CQ head did not clear IRQ" severity failure;

    resetn <= '0'; wait for 30 ns; resetn <= '1'; wait until rising_edge(clk);
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000024", x"00010001");
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000028", x"00001000");
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000030", x"00002000");
    host_write(awvalid, wvalid, awaddr, wdata, wstrb, awready, bvalid, bready, x"00000014", x"00450001");
    host_read(arvalid, araddr, arready, rvalid, rready, rdata, x"0000001C", value);
    assert value(1) = '1' and value(0) = '0' report "invalid CC was not failed closed" severity failure;
    report "RV32_NVME_HOST_AXI_PASS" severity note;
    wait;
  end process;
end architecture sim;
