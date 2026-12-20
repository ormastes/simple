public class Bench {
    public static void main(String[] args) {
        if (args.length != 2) System.exit(2);
        long seed = 0;
        long iterations = 0;
        try {
            seed = Long.parseLong(args[0]);
            iterations = Long.parseLong(args[1]);
        } catch (NumberFormatException error) {
            System.exit(2);
        }
        if (!Long.toString(seed).equals(args[0]) || !Long.toString(iterations).equals(args[1])) System.exit(2);
        if (seed < 0 || seed > 0xffffffffL || iterations < 0 || iterations > 10000000L)
            System.exit(2);
        int state = (int)seed;
        for (long i = 0; i < iterations; i++) {
            state = state * 1664525 + 1013904223;
        }
        System.out.println("lcg_u32=" + Integer.toUnsignedLong(state));
    }
}
