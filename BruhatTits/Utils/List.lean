import Batteries.Data.List.Basic
import Mathlib.Logic.IsEmpty

theorem List.zipWith₃_map {α α' β β' γ γ' δ : Type*} (f : α' → β' → γ' → δ)
    (fa : α → α') (fb : β → β') (fc : γ → γ')
    (la : List α) (lb : List β) (lc : List γ) :
    List.zipWith₃ f (la.map fa) (lb.map fb) (lc.map fc) =
      List.zipWith₃ (fun a b c ↦ f (fa a) (fb b) (fc c)) la lb lc := by
  match la, lb, lc with
  | [], _, _ => simp [List.zipWith₃]
  | _, [], _ => simp [List.zipWith₃]
  | _, _, [] => simp [List.zipWith₃]
  | (a :: as), (b :: bs), (c :: cs) =>
    simp [List.zipWith₃]
    apply List.zipWith₃_map
