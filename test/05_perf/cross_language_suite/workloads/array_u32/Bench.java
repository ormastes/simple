public class Bench {
    public static void main(String[] args) {
        if (args.length != 2) System.exit(2);
        long seed = 0;
        long count = 0;
        try {
            seed = Long.parseLong(args[0]);
            count = Long.parseLong(args[1]);
        } catch (NumberFormatException error) {
            System.exit(2);
        }
        if (!Long.toString(seed).equals(args[0]) || !Long.toString(count).equals(args[1])) System.exit(2);
        if (seed < 0 || seed > 0xffffffffL || count < 0 || count > 2097152)
            System.exit(2);
        int[] values = new int[(int)count];
        int state = (int)seed;
        for (int i = 0; i < values.length; i++) {
            state = state * 1664525 + 1013904223;
            values[i] = state;
        }
        long sum = 0, belowHalf = 0, nonzero = 0;
        for (int value : values) {
            long number = Integer.toUnsignedLong(value);
            sum += number;
            if (number < 2147483648L) belowHalf++;
            if (number != 0) nonzero++;
        }
        System.out.println("array_u32=" + sum + "," + belowHalf + "," + nonzero);
    }
}
