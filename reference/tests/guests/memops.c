#include <stddef.h>
#include <stdint.h>

void *memcpy(void *dest, const void *src, size_t n);
void *memmove(void *dest, const void *src, size_t n);
void *memset(void *dest, int c, size_t n);
int memcmp(const void *lhs, const void *rhs, size_t n);

static uint8_t a[16] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
static uint8_t b[16];

/* a and b after the operations below, then the sign of memcmp(a, b, 8) (0xff: negative) and
   memcmp(b, b, 16). */
static const uint8_t expected[34] = {
    0x01, 0x02, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x0b, 0x0c,
    0x0d, 0x0e, 0x0f, 0x10, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    0xab, 0xab, 0xab, 0xab, 0x00, 0x00, 0x00, 0x00, 0xff, 0x00,
};

// Exercise each residue modulo the largest RV64IM scalar access width.
static int bounded_checks(void) {
  _Alignas(8) uint8_t src[24], dst[24];
  for (size_t i = 0; i < sizeof src; ++i)
    src[i] = (uint8_t)(0x80 + i);
  for (size_t from = 0; from < 8; ++from) {
    for (size_t to = 0; to < 8; ++to) {
      memset(dst, 0x12d, sizeof dst);
      if (memcpy(dst + to, src + from, 9) != dst + to)
        return 70;
      for (size_t i = 0; i < sizeof dst; ++i) {
        uint8_t byte = i >= to && i < to + 9 ? src[from + i - to] : 0x2d;
        if (dst[i] != byte)
          return 71;
      }
    }
    memcpy(dst, src, sizeof src);
    if (memmove(dst + from, dst + from + 1, 9) != dst + from)
      return 72;
    for (size_t i = 0; i < sizeof dst; ++i) {
      uint8_t byte = src[i + (i >= from && i < from + 9)];
      if (dst[i] != byte)
        return 73;
    }
  }
  uint8_t high = 0x80, low = 0x7f;
  if (memcmp(&high, &low, 1) <= 0 || memcmp(&low, &high, 1) >= 0)
    return 74;
  if (memcpy(dst + sizeof dst, src + sizeof src, 0) != dst + sizeof dst ||
      memmove(dst + sizeof dst, dst + sizeof dst, 0) != dst + sizeof dst ||
      memset(dst + sizeof dst, 0x80, 0) != dst + sizeof dst ||
      memcmp(dst + sizeof dst, src + sizeof src, 0) != 0)
    return 75;
  return 0;
}

/* Returns 0 if every byte matches, else 1 + the index of the first mismatching byte. */
int main(void) {
  memcpy(b, a, 8);
  memmove(a + 2, a, 8);
  memset(b + 8, 0x1AB, 4);
  int c1 = memcmp(a, b, 8);
  int c2 = memcmp(b, b, 16);
  uint8_t out[34];
  memcpy(out, a, 16);
  memcpy(out + 16, b, 16);
  out[32] = (uint8_t)(c1 < 0 ? 0xff : c1 > 0 ? 1 : 0);
  out[33] = (uint8_t)c2;
  for (size_t i = 0; i < sizeof out; i++) {
    if (out[i] != expected[i]) {
      return (int)i + 1;
    }
  }
  return bounded_checks();
}
