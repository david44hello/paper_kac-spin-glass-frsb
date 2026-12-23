-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Proofs.IdentificationArray
public import KacSpinGlass.Proofs.CavitySync
public import KacSpinGlass.Proofs.SwapSync
public import KacSpinGlass.Proofs.EnergyIdentity
public import KacSpinGlass.Proofs.Translation
public import KacSpinGlass.Proofs.Chaos
public import KacSpinGlass.Proofs.Transfer

/-!
# The Kac inputs as closed statements

Proposition 3.2 (windows), Proposition 3.4, Lemma 4.1 and Lemma 4.2 in the fully quantified form
used by the assembly of Section 4.3 and Theorems 1.2(a), 1.3(a) and 1.4.
-/

@[expose] public section

namespace KacSpinGlass

open MeasureTheory ProbabilityTheory Filter Topology

/-- Proposition 3.2 (windows), for every model and sequence. -/
theorem window_sync_closed : ident_WindowSyncStatement := by
  intro d hd K rK hK β hβ c hc hca Cβ hAL L _ R hR hLR A₀ hA₀ x₀
  exact prop_3_2_window_proof hd hK hβ hc hca Cβ hAL L R hR hLR A₀ hA₀ x₀

/-- Proposition 3.4, for every model, sequence, test and pair of windows. -/
theorem monomial_sync_closed : ident_MonomialSyncStatement := by
  intro d hd K rK hK β hβ c hc hca Cβ hAL L _ R hR hLR A₀ k f hf x x' s s' hs hs' hdiam
  exact prop_3_4_proof hd hK hβ hc hca Cβ hAL L R hR hLR A₀ f hf x x' s s' hs hs' hdiam

/-- Lemma 4.2, for every model and sequence. -/
theorem energy_closed : ident_EnergyStatement := by
  intro d hd K rK hK β hβ c hc hca Cβ hAL q2 hq2 L _ R hR hLR A₀ hA₀
  exact lemma_4_2_proof kacMoment_translate hd hK hβ hc hca Cβ hAL q2 hq2 L R hR hLR A₀ hA₀
    (prop_3_2_window_proof hd hK hβ hc hca Cβ hAL L R hR hLR A₀ hA₀ fun _ => 0)

/-- Lemma 4.1, for every model and sequence. -/
theorem deviation_closed : ident_DeviationStatement := by
  intro d hd K rK hK β hβ c hc hca Cβ hAL Cons hdev L _ R hR hLR A₀ hA₀
  exact lemma_4_1_transfer hd hK hβ hc hca Cβ hAL Cons hdev L R hR hLR A₀ hA₀

end KacSpinGlass
