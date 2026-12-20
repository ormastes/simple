typedef unsigned char Count;
typedef Count Size;
typedef char *Label;
struct Counters { Size values[2]; Label tag; size_t total; };
struct Unsupported { long double amount; };
struct Missing { Unknown missing; };
