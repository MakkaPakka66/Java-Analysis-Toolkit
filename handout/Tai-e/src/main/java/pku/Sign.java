package pku;

import pascal.taie.ir.exp.ArithmeticExp;

/** The six course signs, plus an internal bottom for uninitialized facts. */
enum Sign {
    BOTTOM(0, ""), NEGATIVE(1, "-"), ZERO(2, "0"),
    NONPOSITIVE(3, "-0"), POSITIVE(4, "+"),
    NONNEGATIVE(6, "+0"), TOP(7, "+-0");

    private final int bits;
    private final String text;

    Sign(int bits, String text) {
        this.bits = bits;
        this.text = text;
    }

    static Sign of(int value) {
        return value < 0 ? NEGATIVE : value == 0 ? ZERO : POSITIVE;
    }

    private static Sign fromBits(int bits) {
        // The domain has no "positive or negative" element: its join is top.
        return switch (bits) {
            case 0 -> BOTTOM;
            case 1 -> NEGATIVE;
            case 2 -> ZERO;
            case 3 -> NONPOSITIVE;
            case 4 -> POSITIVE;
            case 6 -> NONNEGATIVE;
            default -> TOP;
        };
    }

    Sign join(Sign other) {
        return fromBits(bits | other.bits);
    }

    Sign meet(Sign other) {
        return fromBits(bits & other.bits);
    }

    Sign negate() {
        return fromBits(((bits & 1) << 2) | (bits & 2) | ((bits & 4) >> 2));
    }

    Sign arithmetic(ArithmeticExp.Op op, Sign other) {
        if (op == ArithmeticExp.Op.SUB) {
            return arithmetic(ArithmeticExp.Op.ADD, other.negate());
        }
        Sign result = BOTTOM;
        for (int left = -1; left <= 1; left++) {
            if (!contains(left)) continue;
            for (int right = -1; right <= 1; right++) {
                if (other.contains(right)) {
                    result = result.join(atomic(op, left, right));
                }
            }
        }
        return result;
    }

    boolean contains(int sign) {
        return (bits & (1 << (sign + 1))) != 0;
    }

    /** Course arithmetic transfer tables; division truncates towards zero. */
    private static Sign atomic(ArithmeticExp.Op op, int left, int right) {
        return switch (op) {
            case ADD -> {
                if (left == 0) yield of(right);
                if (right == 0 || left == right) yield of(left);
                yield TOP;
            }
            case MUL -> of(left * right);
            case DIV -> {
                // Zero divisors have no normally returning concrete result.
                if (right == 0) yield BOTTOM;
                if (left == 0) yield ZERO;
                yield of(left * right).join(ZERO);
            }
            case REM -> right == 0 ? BOTTOM : of(left).join(ZERO);
            case SUB -> throw new AssertionError("Subtraction is handled as addition");
        };
    }

    @Override
    public String toString() {
        return text;
    }
}
