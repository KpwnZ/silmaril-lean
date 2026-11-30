module
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public import Silmaril.Formats.Sqlite.Integrity.Layout.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Decoder

/-! # The reference decoder is complete for realized files

`decode?` stays untrusted: `checkFile` checks its output against `Realizes`.
These theorems show that check always succeeds. Whenever a file realizes some
database whose header page count passes the decoder's allocation guard
(`PageCountGuard`), `decode?` returns exactly that database and
`checkFile decode?` gives that database's verdict. The guard follows from the
mandatory geometry (`GeometryValid`), which every passing database meets. So a
file passes `checkFile decode?` exactly when it realizes a database meeting the
profile.

Completeness covers every `Realizes` witness, interior and other pages
included: `Realizes` reads those pages only as page-type tags, and so does the
decoder. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem decodeHeader?_of_headerAt {file : Bytes} {header : Header} (h : HeaderAt file header) :
    decodeHeader? file = some header :=
  Proofs.Formats.Sqlite.Integrity.decodeHeader?_of_headerAt h

theorem decodeLeaf?_of_leafAt {page : File.View} {usableSize number : Nat} {leaf : Leaf}
    (h : LeafAt page usableSize number leaf) :
    decodeLeaf? page usableSize number leaf.kind = some leaf :=
  Proofs.Formats.Sqlite.Integrity.decodeLeaf?_of_leafAt h

theorem decodePage?_of_pageAt {file : Bytes} {header : Header} {number : Nat} {page : Page}
    (h : PageAt file header number page) : decodePage? file header number = some page :=
  Proofs.Formats.Sqlite.Integrity.decodePage?_of_pageAt h

/-- Completeness: the decoder returns every realizing database within its
allocation guard. -/
theorem decode?_of_realizes {file : Bytes} {db : Database} (h : Realizes file db)
    (guard : PageCountGuard file db.header) : decode? file = some db :=
  Proofs.Formats.Sqlite.Integrity.decode?_of_realizes h guard

/-- Outside the guard the decoder gives up, so the guard is the only premise. -/
theorem decode?_eq_none_of_realizes {file : Bytes} {db : Database} (h : Realizes file db)
    (guard : ¬ PageCountGuard file db.header) : decode? file = none :=
  Proofs.Formats.Sqlite.Integrity.decode?_eq_none_of_realizes h guard

/-- The mandatory geometry implies the guard: pages are at least 512 bytes and
lie inside the file. -/
theorem pageCountGuard_of_geometry {file : Bytes} {header : Header}
    (h : header.GeometryValid file.length) : PageCountGuard file header :=
  Proofs.Formats.Sqlite.Integrity.pageCountGuard_of_geometry h

/-- Executable acceptance: on a realized file within the guard, `checkFile
decode?` evaluates its `Realizes` check to true and returns the realizing
database's verdict. -/
theorem checkFile_decode {profile : Profile} {policy : Policy} {interp : Interpretation}
    {file : Bytes} {db : Database} (h : Realizes file db) (guard : PageCountGuard file db.header) :
    checkFile decode? profile policy interp file = .checked (check profile policy interp db) :=
  Proofs.Formats.Sqlite.Integrity.checkFile_decode h guard

/-- Every verdict of `checkFile decode?`, characterized on the file. -/
theorem checkFile_decode_iff {profile : Profile} {policy : Policy} {interp : Interpretation}
    {file : Bytes} {verdict : Verdict} :
    checkFile decode? profile policy interp file = .checked verdict ↔
      ∃ db, Realizes file db ∧ PageCountGuard file db.header ∧
        check profile policy interp db = verdict :=
  Proofs.Formats.Sqlite.Integrity.checkFile_decode_iff

/-- `checkFile decode?` gives no verdict exactly when no realizing database
passes the guard (in particular, when the file realizes none). -/
theorem checkFile_decode_undecoded_iff {profile : Profile} {policy : Policy}
    {interp : Interpretation} {file : Bytes} :
    checkFile decode? profile policy interp file = .undecoded ↔
      ∀ db, Realizes file db → ¬ PageCountGuard file db.header :=
  Proofs.Formats.Sqlite.Integrity.checkFile_decode_undecoded_iff

/-- Byte-level exactness: a file passes `checkFile decode?` exactly when it
realizes a database meeting the profile. -/
theorem checkFile_decode_pass_iff {profile : Profile} {policy : Policy}
    {interp : Interpretation} {file : Bytes} :
    checkFile decode? profile policy interp file = .checked .pass ↔
      ∃ db, Realizes file db ∧ profile.Spec policy interp db :=
  Proofs.Formats.Sqlite.Integrity.checkFile_decode_pass_iff

/-- A realized file meeting the mandatory geometry always gets a verdict. -/
theorem checkFile_decode_of_geometry {profile : Profile} {policy : Policy}
    {interp : Interpretation} {file : Bytes} {db : Database} (h : Realizes file db)
    (geometry : db.header.GeometryValid file.length) :
    checkFile decode? profile policy interp file = .checked (check profile policy interp db) :=
  checkFile_decode h (pageCountGuard_of_geometry geometry)

end Silmaril.Formats.Sqlite.Integrity
