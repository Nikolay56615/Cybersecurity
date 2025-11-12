package ru.nsu.lebedev.sha_3_256;

import java.io.FileInputStream;
import java.io.IOException;
import java.security.MessageDigest;

/**
 * Implementation of the SHA-3-256 hash function as per NIST FIPS 202. This class provides a
 * from-scratch implementation of the Keccak sponge construction for SHA-3-256, handling direct file
 * input for hashing. It processes files in a streaming manner to handle large files efficiently
 * without loading the entire file into memory.
 * <p>
 * Security considerations: - Uses try-with-resources for automatic resource management to prevent
 * resource leaks. - Array bounds are managed by Java's built-in checks to prevent buffer overflows.
 * - No dynamic code execution or unsafe memory access; all operations are safe within JVM. -
 * Constant-time operations are not strictly necessary for hash functions without secret keys, but
 * the implementation avoids branches dependent on data where possible. - File reading is done in
 * fixed-size blocks to avoid excessive memory usage.
 */
public class Sha3 {

    private static final int RATE_BYTES = 136;  // r / 8 = 1088 / 8
    private static final int DIGEST_BYTES = 32; // 256 / 8

    private static final long[] RC = {
        0x0000000000000001L, 0x0000000000008082L, 0x800000000000808AL,
        0x8000000080008000L, 0x000000000000808BL, 0x0000000080000001L,
        0x8000000080008081L, 0x8000000000008009L, 0x000000000000008AL,
        0x0000000000000088L, 0x0000000080008009L, 0x000000008000000AL,
        0x000000008000808BL, 0x800000000000008BL, 0x8000000000008089L,
        0x8000000000008003L, 0x8000000000008002L, 0x8000000000000080L,
        0x000000000000800AL, 0x800000008000000AL, 0x8000000080008081L,
        0x8000000000008080L, 0x0000000080000001L, 0x8000000080008008L
    };

    private static final int[][] ROTATION_OFFSETS = {
        {0, 36, 3, 41, 18},
        {1, 44, 10, 45, 2},
        {62, 6, 43, 15, 61},
        {28, 55, 25, 21, 56},
        {27, 20, 39, 8, 14}
    };

    private final long[][] state;

    /**
     * Constructor initializes the state to zero.
     */
    public Sha3() {
        state = new long[5][5];
    }

    /**
     * Applies the Keccak-f[1600] permutation to the state.
     */
    private void keccakf() {
        for (int round = 0; round < 24; round++) {
            // Theta step
            long[] C = new long[5];
            for (int x = 0; x < 5; x++) {
                C[x] = state[x][0] ^ state[x][1] ^ state[x][2] ^ state[x][3] ^ state[x][4];
            }
            long[] D = new long[5];
            for (int x = 0; x < 5; x++) {
                D[x] = C[(x + 4) % 5] ^ Long.rotateLeft(C[(x + 1) % 5], 1);
            }
            for (int x = 0; x < 5; x++) {
                for (int y = 0; y < 5; y++) {
                    state[x][y] ^= D[x];
                }
            }

            // Rho step
            for (int x = 0; x < 5; x++) {
                for (int y = 0; y < 5; y++) {
                    state[x][y] = Long.rotateLeft(state[x][y], ROTATION_OFFSETS[x][y]);
                }
            }

            // Pi step
            long[][] temp = new long[5][5];
            for (int x = 0; x < 5; x++) {
                for (int y = 0; y < 5; y++) {
                    temp[x][y] = state[(x + 3 * y) % 5][x];
                }
            }
            for (int x = 0; x < 5; x++) {
                System.arraycopy(temp[x], 0, state[x], 0, 5);
            }
            // Chi step
            for (int y = 0; y < 5; y++) {
                long[] row = new long[5];
                for (int x = 0; x < 5; x++) {
                    row[x] = state[x][y];
                }
                for (int x = 0; x < 5; x++) {
                    state[x][y] = row[x] ^ ((~row[(x + 1) % 5]) & row[(x + 2) % 5]);
                }
            }

            // Iota step
            state[0][0] ^= RC[round];
        }
    }

    /**
     * XORs a block of bytes into the state (little-endian byte order within lanes).
     *
     * @param block the byte block to XOR (length <= RATE_BYTES)
     */
    private void xorBlock(byte[] block) {
        int pos = 0;
        outer:
        for (int y = 0; y < 5; y++) {
            for (int x = 0; x < 5; x++) {
                long lane = 0L;
                for (int b = 0; b < 8; b++) {
                    if (pos >= block.length) {
                        break outer;
                    }
                    lane |= ((long) (block[pos] & 0xFF)) << (b * 8);
                    pos++;
                }
                state[x][y] ^= lane;
            }
        }
    }

    /**
     * Computes the SHA-3-256 hash of the file at the given path.
     *
     * @param filePath the path to the file
     * @return the 32-byte hash
     * @throws IOException if file reading fails
     */
    public byte[] digest(String filePath) throws IOException {
        try (FileInputStream fis = new FileInputStream(filePath)) {
            byte[] block = new byte[RATE_BYTES];
            int len;
            while ((len = fis.read(block)) == RATE_BYTES) {
                xorBlock(block);
                keccakf();
            }
            // Handle last block (len < RATE_BYTES or 0 if empty at end)
            if (len < 0) {
                len = 0;
            }
            int q = RATE_BYTES - len;
            if (q == 1) {
                block[len] = (byte) 0x86;
            } else {
                block[len] = (byte) 0x06;
                for (int i = len + 1; i < RATE_BYTES - 1; i++) {
                    block[i] = 0;
                }
                block[RATE_BYTES - 1] = (byte) 0x80;
            }
            xorBlock(block);
            keccakf();

            // Squeeze the digest
            byte[] hash = new byte[DIGEST_BYTES];
            int pos = 0;
            outer:
            for (int y = 0; y < 5; y++) {
                for (int x = 0; x < 5; x++) {
                    long lane = state[x][y];
                    for (int b = 0; b < 8; b++) {
                        if (pos >= DIGEST_BYTES) {
                            break outer;
                        }
                        hash[pos] = (byte) (lane >>> (b * 8));
                        pos++;
                    }
                }
            }
            return hash;
        }
    }

    /**
     * Converts a byte array to a hexadecimal string.
     *
     * @param bytes the byte array
     * @return the hex string
     */
    public static String toHex(byte[] bytes) {
        StringBuilder sb = new StringBuilder();
        for (byte b : bytes) {
            sb.append(String.format("%02x", b & 0xFF));
        }
        return sb.toString();
    }

    public static void main(String[] args) throws Exception {
        if (args.length == 0) {
            System.out.println("Usage: java Sha3 <file_path>");
            return;
        }
        String filePath = args[0];
        Sha3 sha3 = new Sha3();
        byte[] hash = sha3.digest(filePath);
        System.out.println("Implemented SHA3-256: " + toHex(hash));

        // Reference using Java's built-in (for comparison)
        MessageDigest md = MessageDigest.getInstance("SHA3-256");
        try (FileInputStream fis = new FileInputStream(filePath)) {
            byte[] buffer = new byte[8192];
            int len;
            while ((len = fis.read(buffer)) > 0) {
                md.update(buffer, 0, len);
            }
        }
        byte[] refHash = md.digest();
        System.out.println("Reference   SHA3-256: " + toHex(refHash));
    }
}
