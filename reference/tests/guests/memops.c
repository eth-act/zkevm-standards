#include <stddef.h>
#include <stdint.h>

void *memcpy(void *dest, const void *src, size_t n);
void *memmove(void *dest, const void *src, size_t n);
void *memset(void *dest, int c, size_t n);
int memcmp(const void *lhs, const void *rhs, size_t n);

static uint8_t src[] = {0xde, 0x11, 0x80, 0xff, 0x22, 0xad};
static uint8_t dest[] = {0x5a, 0x99, 0x99, 0x99, 0x99, 0xa5};
static uint8_t move[] = {0x3c, 1, 2, 3, 4, 5, 6, 0xc3};

static int matches(const uint8_t *actual, const uint8_t *expected, size_t n) {
  for (size_t i = 0; i < n; ++i) {
    if (actual[i] != expected[i]) {
      return 0;
    }
  }
  return 1;
}

int main(void) {
  if (memcpy(dest + 1, src + 1, 4) != dest + 1 ||
      !matches(dest, (const uint8_t[]){0x5a, 0x11, 0x80, 0xff, 0x22, 0xa5}, sizeof dest) ||
      !matches(src, (const uint8_t[]){0xde, 0x11, 0x80, 0xff, 0x22, 0xad}, sizeof src)) {
    return 1;
  }

  if (memmove(move + 2, move + 1, 5) != move + 2 ||
      !matches(move, (const uint8_t[]){0x3c, 1, 1, 2, 3, 4, 5, 0xc3}, sizeof move)) {
    return 2;
  }
  if (memmove(move + 1, move + 2, 5) != move + 1 ||
      !matches(move, (const uint8_t[]){0x3c, 1, 2, 3, 4, 5, 5, 0xc3}, sizeof move)) {
    return 3;
  }
  if (memmove(move + 1, move + 1, 5) != move + 1 ||
      !matches(move, (const uint8_t[]){0x3c, 1, 2, 3, 4, 5, 5, 0xc3}, sizeof move)) {
    return 4;
  }

  if (memset(dest + 2, 0x17f, 2) != dest + 2 ||
      !matches(dest, (const uint8_t[]){0x5a, 0x11, 0x7f, 0x7f, 0x22, 0xa5}, sizeof dest)) {
    return 5;
  }
  /* The first mismatch is 0x7f vs 0x80; the later 0xff vs 0x00 must not decide. */
  uint8_t lo[] = {0x11, 0x7f, 0xff};
  uint8_t hi[] = {0x11, 0x80, 0x00};
  if (memcmp(lo, hi, sizeof lo) >= 0 || memcmp(hi, lo, sizeof hi) <= 0 ||
      memcmp(lo, hi, 1) != 0 ||
      !matches(lo, (const uint8_t[]){0x11, 0x7f, 0xff}, sizeof lo) ||
      !matches(hi, (const uint8_t[]){0x11, 0x80, 0x00}, sizeof hi)) {
    return 6;
  }

  if (memcpy(dest + 1, src + 1, 0) != dest + 1 ||
      memmove(dest + 2, dest + 1, 0) != dest + 2 ||
      memset(dest + 3, 0, 0) != dest + 3 || memcmp(lo, hi, 0) != 0 ||
      !matches(dest, (const uint8_t[]){0x5a, 0x11, 0x7f, 0x7f, 0x22, 0xa5}, sizeof dest) ||
      !matches(src, (const uint8_t[]){0xde, 0x11, 0x80, 0xff, 0x22, 0xad}, sizeof src)) {
    return 7;
  }
  return 0;
}
