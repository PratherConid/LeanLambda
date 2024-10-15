import Lean

theorem List.length_one_eq {a b : α} : [a] = [b] ↔ a = b := by simp

theorem List.length_two_eq {a b c d : α} : [a, b] = [c, d] ↔ a = c ∧ b = d := by simp

def List.find_string_not_in (xs : List String) := String.pushn "" '0' (List.foldr max 0 (xs.map String.length) + 1)

theorem List.find_string_not_in_longer (xs : List String) : ∀ x, x ∈ xs → x.length < (xs.find_string_not_in).length := by
  rw [List.find_string_not_in, String.length_pushn, String.length_empty, Nat.zero_add]
  induction xs <;> intro x
  case nil => simp
  case cons x' xs IH =>
    intro h; rw [mem_cons] at h
    rw [map_cons, List.foldr_cons, ← Nat.add_max_add_right]
    cases h
    case inl heqxx' => rw [heqxx']; apply Nat.le_max_left
    case inr hx => apply Nat.le_trans (IH _ hx) (Nat.le_max_right _ _)

theorem List.find_string_not_in_not_in (xs : List String) : xs.find_string_not_in ∉ xs := by
  intro h; have h' := List.find_string_not_in_longer _ _ h; simp at h'

theorem List.exists_string_not_in (xs : List String) : ∃ x, x ∉ xs := by
  exists xs.find_string_not_in; apply List.find_string_not_in_not_in
