# Entry closure snapshot membership

The spec compares the admitted selection and error strings for canonical and legacy snapshot orders. It covers gaps in the inventory, selection order, identical repeated rows, conflicting rows, unknown members, malformed rows, incomplete selections, duplicate selections, and snapshot errors taking precedence over selection errors.

On canonical input the inventory cursor advances at most once per inventory entry. The membership dictionary holds one key per distinct requested identity. For a request selecting two of 50,579 unique snapshot identities, the old snapshot dictionary held 50,579 keys and its request dictionary held two. The new membership dictionary holds two. These are structural key counts for the stated fixture size. Inventory decoding, snapshot row materialization, and full visibility validation still run. Wall time and peak memory require measurements from a compiler built with the change.
