# Native window access framing

Run the [native window request reader SSpec](../../../../../test/01_unit/app/ui/native_window_request_reader_spec.spl).

- Split the header terminator and a Korean UTF-8 scalar across separate reads.
  The window request stays pending until both the header and body are complete.
- Send two Content-Length fields or extra bytes beyond the declared body.
  The reader refuses the request before it can invoke a window action.

The installed IDE check exercises desktop input while its access listener holds
an incomplete request. The framing examples exercise the reader independently.

- Hold one loopback client's headers open while a second sends a complete request.
  The second dispatches without waiting for the first client, and closing the
  lane clears its remaining connections.
