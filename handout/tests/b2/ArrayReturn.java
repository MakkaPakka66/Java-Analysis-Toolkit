package b2;

import benchmark.internal.Benchmark;

public class ArrayReturn {
    public static int ArrayReturn(int n) {
        int[] a = create(n);
        int[] b = a;
        for (int i = 0; i < 7; i = i + 1) {
            b = create(n);
        }
        if (n == 0) {
            Benchmark.reach(1);
        }
        if (n == 22) {
            a[0] = 9;
            if (b[0] == 0 && b[21] == 4 && a[0] == 9) {
                Benchmark.reach(2);
            }
            if (b[0] == 9 || a[21] != 4) {
                Benchmark.reach(3);
            }
        }
        return b.length;
    }

    static int[] create(int n) {
        int[] a = new int[n];
        if (n > 1) {
            a[n - 1] = 4;
        }
        return a;
    }
}
