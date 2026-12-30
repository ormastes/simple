# A fold writes the whole image while every request waits (2026-12-25)

`PureLogWriterV1.fold_held` builds, writes and syncs the new database image in one
call. The sign-on server calls it within an event, so all requests wait for it.

Measured with 4096 logins (an image of about 2 MB, a log of 4 MB, rc.78 native):

- 126 ms elapsed (median) on a calm host, about 82 ms of it processor time;
- 858 ms elapsed (median of 10, 343 to 3302) at a load of about 100. A control that
  only writes and syncs as many bytes took 125 ms (median) then, and 3.5 s once.

So the elapsed time depends on the disk, and a limit of 250 ms cannot be kept on a busy
host as long as the write happens within one event.

Wanted: write the image in pieces over several events, while the old log goes on, and
switch to it at the end. Before it is built it needs a design page, reviewed: each state
of the files on the disk, a switch that was half done, and what a start does with it.
