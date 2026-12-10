import Mathlib

namespace OMA.S_mo_236540

/-- Dual round trips preserve the additive group of a rank-two lattice. -/
theorem hom_iso_prod_of_round_trip {E H : Type*} [AddCommGroup E] [AddCommGroup H]
    [Module.IsTorsionFree ℤ H] (hE : Nonempty (E ≃+ ℤ × ℤ))
    (f : E →ₗ[ℤ] H) (g : H →ₗ[ℤ] E) {d : ℤ} (hd : d ≠ 0)
    (hgf : ∀ x, g (f x) = d • x) (hfg : ∀ y, f (g y) = d • y) :
    Nonempty (H ≃+ ℤ × ℤ) := by
  obtain ⟨e⟩ := hE
  have : Module.Free ℤ E := Module.Free.of_equiv e.toIntLinearEquiv.symm
  have hf : Function.Injective f := fun x y h => smul_right_injective E hd <| by
    simpa only [← hgf] using congrArg g h
  have hg : Function.Injective g := fun x y h => smul_right_injective H hd <| by
    simpa only [← hfg] using congrArg f h
  have : Module.Finite ℤ E := Module.Finite.equiv e.toIntLinearEquiv.symm
  have : Module.Finite ℤ H := Module.Finite.of_injective g hg
  have hr := le_antisymm (LinearMap.finrank_le_finrank_of_injective hg)
    (LinearMap.finrank_le_finrank_of_injective hf)
  exact ⟨(LinearEquiv.ofFinrankEq (R := ℤ) H E hr).toAddEquiv.trans e⟩

end OMA.S_mo_236540
