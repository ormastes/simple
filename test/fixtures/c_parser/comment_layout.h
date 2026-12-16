/* Packet layout
*/ #define DATA_WIDTH 4 /* reserved for the next revision
struct Packet { int wrong; };
*/ struct Packet { uint8_t data[DATA_WIDTH]; };
