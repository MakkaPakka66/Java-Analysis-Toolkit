package b2;

import benchmark.internal.Benchmark;

public class InputVersion {
    public static int InputVersion(int n, int[] a, int[] b, int k) {
        if (a.length != 2 || b.length != 2) {
            return 0;
        }
        if (a[0] != 1 || b[0] != -1) {
            return 0;
        }
        int x = a[1];
        int y = b[1];
        a[1] = y + 6;
        b[1] = x - 4;
        n = n + 5;
        k = k - 3;
        if (a[1] == 10 && b[1] == -7 && n == 8 && k == -5) {
            Benchmark.reach(1);
        }
        if (a[1] == 2 && b[1] == 3 && n == -1 && k == 4) {
            Benchmark.reach(2);
        }
        if (a[1] != y + 6 || b[1] != x - 4) {
            Benchmark.reach(3);
        }
        return a[1] + b[1];
    }
}
