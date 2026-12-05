#include <stddef.h>
#include <stdint.h>

/* Zero-initialised data lives in .bss (p_memsz > p_filesz); the loader must zero it. */
static uint8_t z[8192];
static volatile uint8_t file_bytes[] = {0x73, 0x00, 0xfe, 0x41};

int main(void) {
  if (file_bytes[0] != 0x73 || file_bytes[1] != 0 ||
      file_bytes[2] != 0xfe || file_bytes[3] != 0x41) {
    return 2;
  }
  const volatile uint8_t *p = z;
  for (size_t i = 0; i < sizeof z; i++) {
    if (p[i]) {
      return 1;
    }
  }
  return 0;
}
