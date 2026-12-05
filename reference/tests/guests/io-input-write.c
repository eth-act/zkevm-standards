#include <stddef.h>
#include <stdint.h>

#include "zkvm_io.h"

int main(void) {
  const uint8_t *input;
  size_t size;
  read_input(&input, &size);
  if (size != 3 || input[0] != 0x41)
    return 1;
  /* Target the initialized, read-only input with the host's checked pointer store. */
  read_input((const uint8_t **)(void *)input, &size);
  return 0;
}
