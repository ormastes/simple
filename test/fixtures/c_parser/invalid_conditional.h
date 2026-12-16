#if 0
struct Packet { int tag; };
#else if SERIAL
struct Packet { char tag; };
#endif
