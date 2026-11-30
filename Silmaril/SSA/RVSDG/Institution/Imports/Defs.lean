module

public import Silmaril.SSA.RVSDG.Institution.Defs

/-! # Named imports with fixed RVSDG port profiles -/

@[expose] public section

namespace Silmaril.SSA.RVSDG.Institution.Imports

open CategoryTheory

universe u v w
variable {V S : Type u}

/-- A primitive import's ordered input and output ports. -/
structure Profile (V S : Type u) where
  inputs : Ports (PortType V S)
  outputs : Ports (PortType V S)

/-- Each import name determines a single profile over the fixed sorts. -/
structure Signature (V S : Type u) where
  Name : Type v
  profile : Name → Profile V S

variable {A B : Signature.{u, v} V S}

/-- Change the import names while preserving their full profiles. -/
structure Signature.Hom (A B : Signature.{u, v} V S) : Type (max u v) where
  mapName : A.Name → B.Name
  preservesProfile : ∀ name, B.profile (mapName name) = A.profile name

instance : Category.{max u v} (Signature.{u, v} V S) where
  Hom := Signature.Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.mapName ∘ f.mapName, fun name =>
    (g.preservesProfile (f.mapName name)).trans (f.preservesProfile name)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The RVSDG opcodes at a pair of port lists are the names with that profile. -/
abbrev Signature.Opcode (A : Signature.{u, v} V S) : Dialect.{u, v} V S :=
  fun ins outs => { name : A.Name // A.profile name = ⟨ins, outs⟩ }

/-- Use an import name directly at its declared ports. -/
def Signature.call (A : Signature.{u, v} V S) (name : A.Name) :
    A.Opcode (A.profile name).inputs (A.profile name).outputs :=
  ⟨name, rfl⟩

/-- Bind a primitive import in a region and make its outputs available to the continuation. -/
def Signature.bind (A : Signature.{u, v} V S) (name : A.Name)
    {args outs : Ports (PortType V S)} {past sigs : List (Ports (PortType V S))}
    (inputs : Wires args past (A.profile name).inputs)
    (rest : Term A.Opcode args (past ++ [(A.profile name).outputs]) sigs outs) :
    Term A.Opcode args past ((A.profile name).outputs :: sigs) outs :=
  .bind ⟨_, .simple (A.call name), inputs, fun i => i.elim0⟩ (fun i => i.elim0) rest

def Signature.Hom.opcodeMap (f : Signature.Hom A B) : OpcodeMap A.Opcode B.Opcode :=
  fun op => ⟨f.mapName op.val, (f.preservesProfile op.val).trans op.property⟩

/-- Interpret import signatures and their morphisms as RVSDG dialects and opcode maps. -/
def Signature.toRVSDG (V S : Type u) :
    Signature.{u, v} V S ⥤ Institution.Signature.{u, v} V S where
  obj A := ⟨A.Opcode⟩
  map f := ⟨Signature.Hom.opcodeMap f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Model (A : Signature.{u, v} V S) := RVSDG.Model.{u, v, w} A.Opcode

/-- Interpret imports by name at their declared profiles. -/
def Model.ofImports (A : Signature.{u, v} V S) (value : V → Type w) (state : S → Type w)
    (run : ∀ name : A.Name, Tuple (PortType.Val value state) (A.profile name).inputs →
      Tuple (PortType.Val value state) (A.profile name).outputs) : Model A where
  value := value
  state := state
  run op := Eq.ndrec (motive := fun p : Profile V S =>
    Tuple (PortType.Val value state) p.inputs → Tuple (PortType.Val value state) p.outputs)
    (run op.val) op.property

abbrev Equation (A : Signature.{u, v} V S) := Institution.Equation A.Opcode

abbrev Equation.map (f : A ⟶ B) (e : Equation A) : Equation B :=
  Institution.Equation.map (Signature.Hom.opcodeMap f) e

abbrev reduct (f : A ⟶ B) (m : Model.{u, v, w} B) : Model.{u, v, w} A :=
  Institution.reduct (Signature.Hom.opcodeMap f) m

end Silmaril.SSA.RVSDG.Institution.Imports
