#ifdef SERIAL
typedef struct Packet {
    unsigned int flags : 3;
    uint8_t data[4];
} Packet;
#endif
