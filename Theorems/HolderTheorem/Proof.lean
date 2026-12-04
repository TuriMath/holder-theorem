import Theorems.HolderTheorem.A
import Theorems.HolderTheorem.S1
import Theorems.HolderTheorem.S2
import Theorems.HolderTheorem.Gamma

namespace TuriMath.HolderTheorem

theorem main : A.Statement := by
  intro n ⟨P, hP, hv⟩
  have h1 := glue_ne_zero n P hP
  have h2 := glue_Rel n P hv
  obtain ⟨Q, hQ, hRQ, c, hc, d, hid⟩ := S1 n (Rel n) (Rel_sub n) (Rel_mul n) (Rel_sigma n) ⟨_, h1, h2⟩
  obtain ⟨κ, hκ, hQe⟩ := S2 n c hc d Q hQ hid
  exact not_Rel_monomial n c hc d κ hκ (hQe ▸ hRQ)

end TuriMath.HolderTheorem
