module

public section

namespace Freigen

class Enum (α : Type u) where
  toList' : List α
  mem_toList' : ∀ a, a ∈ toList'

namespace Enum

abbrev toList (α : Type u) [Enum α] : List α := toList'

theorem mem_toList [Enum α] (a : α) : a ∈ toList α := mem_toList' a

instance : Enum Unit := ⟨[()], fun () => List.mem_singleton_self _⟩

instance : Enum Empty := ⟨[], nofun⟩

end Enum

end Freigen
