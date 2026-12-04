/-
  Entelia Engine — root module
  Source: `spec/engine.md`.

  - `Machine`: the general distributed machine (§1)
  - `Data`: the Engine's Kernel instance; logical and physical values (E2.2)
  - `Store`: Store layout and protocol messages (E2.3, E4.1, E4.2, E6.1)
  - `Representation`: resolution, decoding, representation invariants (E2.4)
  - `Runtime`: the Engine program and the Runtime system (E2.1, §4–§7)
  - `Worker`: Worker contract (§3)
  - `Obligations`: Indexer contracts and E-T1 … E-T12 (§8)
  - `Witness`: a concrete run of the Runtime (E8.3)
-/

import Entelia.Engine.Machine
import Entelia.Engine.Data
import Entelia.Engine.Store
import Entelia.Engine.Representation
import Entelia.Engine.Runtime
import Entelia.Engine.Worker
import Entelia.Engine.Obligations
import Entelia.Engine.Witness
import Entelia.Engine.Proofs
import Entelia.Engine.Bounds
import Entelia.Engine.Safety
import Entelia.Engine.Protocol
import Entelia.Engine.Origin
import Entelia.Engine.Fresh
import Entelia.Engine.Agree
import Entelia.Engine.Frame
import Entelia.Engine.Valid
import Entelia.Engine.Prov
import Entelia.Engine.Refine
import Entelia.Engine.Input
import Entelia.Engine.NoDup
import Entelia.Engine.Main
import Entelia.Engine.Trusted
import Entelia.Engine.UserOut
import Entelia.Engine.Live
import Entelia.Engine.Genesis
import Entelia.Engine.Record
import Entelia.Engine.Index.Know
import Entelia.Engine.Index.Trie
import Entelia.Engine.Index.Cache
import Entelia.Engine.Index.Lookup
import Entelia.Engine.Index.Write
import Entelia.Engine.Index.Codec
import Entelia.Engine.Semantics.Store
import Entelia.Engine.Semantics.Runtime
import Entelia.Engine.Semantics.Contracts
import Entelia.Engine.Semantics.Prov
import Entelia.Engine.Semantics.Safety
import Entelia.Engine.Semantics.Refine
import Entelia.Engine.Semantics.Atomic
import Entelia.Engine.Semantics.Arrival
import Entelia.Engine.Semantics.Independence
import Entelia.Engine.Semantics.Control
import Entelia.Engine.Semantics.Boundary
import Entelia.Engine.Semantics.Trusted
import Entelia.Engine.Semantics.Recovery
import Entelia.Engine.Semantics.Witness
import Entelia.Engine.Semantics.Stable
