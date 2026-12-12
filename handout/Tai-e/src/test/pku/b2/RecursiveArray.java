package b2;

import benchmark.internal.Benchmark;

public class RecursiveArray {
    public static int RecursiveArray(int[] a) {
        if (a.length != 3) {
            return 0;
        }
        int x = a[0];
        int y = a[1];
        int z = a[2];
        int n = fill(a, 0);
        if (a[0] == x + 1 && a[1] == y + 2 && a[2] == z + 3 && n == 6) {
            Benchmark.reach(1);
        }
        if (a[1] != y + 2 || n != 6) {
            Benchmark.reach(2);
        }
        if (a[0] + a[1] == 15 && a[1] - a[2] == 4 && a[2] == 3) {
            Benchmark.reach(3);
        }
        return n;
    }

    static int fill(int[] a, int i) {
        if (i == a.length) {
            return 0;
        }
        a[i] = a[i] + i + 1;
        return i + 1 + fill(a, i + 1);
    }
}
