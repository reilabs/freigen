module

public import Freiwire.F2Z.Examples.EcdsaP256.Impl
meta import Freiwire.F2Z.Examples.EcdsaP256.Impl

public section

/-!
# Prehashed digest verification circuit size

Direct construction of the standalone ECDSA-P256 verifier with a 256-bit message hash supplied as
input. SHA-256 is not part of this circuit.

Building the circuit takes several seconds in the interpreter. This check lives in its own module,
which needs only the implementation, so that it runs alongside the proofs instead of after them.
-/

namespace Freiwire.F2Z.Examples.EcdsaP256

/--
info: { mRows := 1215663, mCols := 1215663, r1csRows := 7061 }
-/
#guard_msgs in
#eval verifyDigestCS.2.stats

end Freiwire.F2Z.Examples.EcdsaP256
