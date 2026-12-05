int main(void) {
    volatile unsigned char *const file = (volatile unsigned char *) -4UL;
    volatile unsigned char *const bss = (volatile unsigned char *) -1UL;
    if (*file != 0xa5 || *bss != 0)
        return 1;
    *bss = 0x5a;
    return *bss != 0x5a || *file != 0xa5;
}
