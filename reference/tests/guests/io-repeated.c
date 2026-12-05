#include <stddef.h>
#include <stdint.h>

#include "zkvm_io.h"

struct read_result {
  volatile uint64_t before;
  const uint8_t *input;
  volatile uint64_t between;
  size_t size;
  volatile uint64_t after;
};

_Static_assert(offsetof(struct read_result, input) == 8, "RV64 pointer slot offset");
_Static_assert(offsetof(struct read_result, size) == 24, "RV64 size slot offset");
_Static_assert(sizeof(struct read_result) == 40, "RV64 result object size");

int main(void) {
  struct read_result first = {11, NULL, 12, 0, 13};
  struct read_result second = {21, NULL, 22, 0, 23};
  read_input(&first.input, &first.size);
  read_input(&second.input, &second.size);
  if (first.before != 11 || first.between != 12 || first.after != 13 ||
      second.before != 21 || second.between != 22 || second.after != 23)
    return 1;
  if (first.size != 3 || second.size != 3 || !first.input || !second.input)
    return 2;
  if (first.input != second.input || first.input[0] != 0x41 ||
      first.input[1] != 0 || first.input[2] != 0x42)
    return 3;
  write_output(first.input, 2);
  write_output(second.input + 1, 2);
  return 0;
}
