-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KacSpinGlass.Limit.TypedDefs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent samples of two types

The samples of the labels of type `a` are i.i.d. from a law `μ a`; in the definitions they are the
coordinates of i.i.d. pairs from `μ false ⊗ μ true`.

* `tlim_integral_inj`: the mean of a function of the samples of finitely many labels is its mean
  under the product of the laws of their types.
* `tlim_map_shuffle`: the law does not change when the labels of each type are permuted.
* `tlim_sample_ae`: a property that holds almost surely for one sample of each type holds almost
  surely for all samples.
-/

@[expose] public section

namespace KacSpinGlass.Limit

open MeasureTheory ProbabilityTheory

section Typed

variable {V : Type*}

/-- The sequence of pairs of a family of samples. -/
def tlimPair (u : TLabel → V) : ℕ → V × V := fun i => (u (false, i), u (true, i))

theorem tlim_tsample_pair (u : TLabel → V) (l : TLabel) : tsample (tlimPair u) l = u l := by
  obtain ⟨a, i⟩ := l
  cases a <;> rfl

/-- The sequence of pairs after a permutation of the labels of each type. -/
def tlimShuffle (s : Bool → Equiv.Perm ℕ) (v : ℕ → V × V) : ℕ → V × V :=
  fun i => ((v (s false i)).1, (v (s true i)).2)

theorem tlim_tsample_shuffle (s : Bool → Equiv.Perm ℕ) (v : ℕ → V × V) (l : TLabel) :
    tsample (tlimShuffle s v) l = tsample v (tperm s l) := by
  obtain ⟨a, i⟩ := l
  cases a <;> rfl

theorem tlim_tperm_injective (s : Bool → Equiv.Perm ℕ) : Function.Injective (tperm s) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
  exact congrArg _ ((s a).injective h2)

variable [MeasurableSpace V]

theorem tlim_measurable_pair : Measurable (tlimPair : (TLabel → V) → ℕ → V × V) := by
  unfold tlimPair
  fun_prop

theorem tlim_measurable_shuffle (s : Bool → Equiv.Perm ℕ) :
    Measurable (tlimShuffle s : (ℕ → V × V) → ℕ → V × V) := by
  unfold tlimShuffle
  fun_prop

theorem tlim_measurable_tsample (l : TLabel) :
    Measurable fun v : ℕ → V × V => tsample v l := by
  unfold tsample
  split_ifs <;> fun_prop

variable (μ : Bool → Measure V) [∀ a, IsProbabilityMeasure (μ a)]

/-- One pair, as a function on the two types. -/
theorem tlim_map_bool :
    (Measure.infinitePi μ).map (fun w : Bool → V => (w false, w true)) =
      (μ false).prod (μ true) := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hm : Measurable fun w : Bool → V => (w false, w true) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht), Measure.infinitePi_eq_pi]
  have h : (fun w : Bool → V => (w false, w true)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi fun a : Bool => if a then t else s := by
    ext w
    simp
  rw [h, Measure.pi_pi]
  simp [mul_comm]

/-- **The pairs of independent samples** of the two types are i.i.d. pairs. -/
theorem tlim_map_pair :
    (Measure.infinitePi fun l : TLabel => μ l.1).map tlimPair =
      Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true) := by
  have h1 : (Measure.infinitePi fun l : TLabel => μ l.1).map
      (fun u (p : ℕ × Bool) => u p.swap) = Measure.infinitePi fun p : ℕ × Bool => μ p.2 :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => μ l.1)
      (f := (Prod.swap : ℕ × Bool → TLabel)) Prod.swap_injective
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Bool) fun _ a => μ a
  have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => Measure.infinitePi μ)
    (f := fun _ (w : Bool → V) => (w false, w true)) fun _ => by fun_prop
  simp_rw [tlim_map_bool] at h3
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The samples of finitely many different labels are independent. -/
theorem tlim_map_inj {ι : Type*} [Fintype ι] {e : ι → TLabel} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)).map
      (fun v i => tsample v (e i)) = Measure.pi fun i => μ (e i).1 := by
  rw [← tlim_map_pair μ, Measure.map_map (Measurable.of_eval fun i => tlim_measurable_tsample _)
    tlim_measurable_pair]
  have h : (fun (v : ℕ → V × V) i => tsample v (e i)) ∘ tlimPair =
      fun (u : TLabel → V) i => u (e i) := by
    funext u i
    exact tlim_tsample_pair u (e i)
  rw [h, Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => μ l.1) he,
    Measure.infinitePi_eq_pi]

/-- **The mean of a function of the samples of finitely many labels.** -/
theorem tlim_integral_inj {ι : Type*} [Fintype ι] {e : ι → TLabel} (he : Function.Injective e)
    {f : (ι → V) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi fun i => μ (e i).1)) :
    ∫ v, f (fun i => tsample v (e i))
        ∂(Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)) =
      ∫ w, f w ∂(Measure.pi fun i => μ (e i).1) := by
  have hm : Measurable fun (v : ℕ → V × V) i => tsample v (e i) :=
    Measurable.of_eval fun i => tlim_measurable_tsample _
  rw [← tlim_map_inj μ he, integral_map hm.aemeasurable]
  rwa [tlim_map_inj μ he]

/-- **Permuting the labels of each type does not change the law.** -/
theorem tlim_map_shuffle (s : Bool → Equiv.Perm ℕ) :
    (Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)).map (tlimShuffle s) =
      Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true) := by
  have h : tlimShuffle s ∘ tlimPair = tlimPair ∘ fun (u : TLabel → V) l => u (tperm s l) := rfl
  conv_lhs => rw [← tlim_map_pair μ]
  rw [Measure.map_map (tlim_measurable_shuffle s) tlim_measurable_pair, h,
    ← Measure.map_map tlim_measurable_pair (by fun_prop),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun l : TLabel => μ l.1)
      (tlim_tperm_injective s)]
  exact tlim_map_pair μ

theorem tlim_sample_ae {p : V → Prop} (h : ∀ a, ∀ᵐ x ∂μ a, p x) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ => (μ false).prod (μ true)), ∀ l, p (tsample v l) := by
  rw [ae_all_iff]
  rintro ⟨a, i⟩
  have h1 := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (μ false).prod (μ true)) i).quasiMeasurePreserving
  cases a
  · exact h1.ae (Measure.quasiMeasurePreserving_fst.ae (h false))
  · exact h1.ae (Measure.quasiMeasurePreserving_snd.ae (h true))

end Typed

end KacSpinGlass.Limit
