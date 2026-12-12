package b2;

import benchmark.internal.Benchmark;

public class CopyOwnership {
    public static int CopyOwnership(int[] a) {
        if (a.length != 4) {
            return 0;
        }
        int[] b = new int[a.length];
        for (int i = 0; i < a.length; i = i + 1) {
            b[i] = a[a.length - i - 1];
        }
        if (a.length == 4) {
            int x = a[0];
            b[3] = b[3] + 4;
            if (a[0] == x && b[3] == x + 4 && b[0] == a[3] && b[1] == 4 && b[2] == 6 && x == 2 && a[3] == 8) {
                Benchmark.reach(1);
            }
            if (a[0] != x || b[3] != x + 4) {
                Benchmark.reach(2);
            }
            if (3 * b[0] + 2 * b[1] == 285 && 2 * b[0] - 5 * b[1] == -285 && b[2] == 10 && b[3] == -12) {
                Benchmark.reach(3);
            }
        }
        return b.length;
    }
}
