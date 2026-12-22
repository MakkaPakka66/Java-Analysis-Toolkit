public final class Algorithms {
    private Algorithms() {
    }

    public static int absoluteDifference(int a, int b) {
        if (a >= b) {
            return a - b;
        }
        return b - a;
    }

    public static int firstPositive(int[] values) {
        for (int i = 0; i < values.length; i++) {
            if (values[i] > 0) {
                return i + 1;
            }
        }
        return 0;
    }
}
