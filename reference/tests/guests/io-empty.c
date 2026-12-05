#include <stddef.h>
#include <stdint.h>

#include "zkvm_io.h"

int main(void) {
  const uint8_t *first, *second;
  size_t first_size = 1, second_size = 2;
  read_input(&first, &first_size);
  read_input(&second, &second_size);
  if (first_size != 0 || second_size != 0)
    return 1;
  write_output(NULL, 0);
  return 0;
}
