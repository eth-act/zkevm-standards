/* The exit hook must ignore bits of a0 above the C int result. */
__attribute__((naked)) int main(void) {
    __asm__("li a0, 1\n\tslli a0, a0, 63\n\tret");
}
