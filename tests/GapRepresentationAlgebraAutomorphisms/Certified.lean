import GapRepresentationAlgebraAutomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentationAlgebraAutomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentationAlgebraAutomorphisms "article.tex" using GapRepresentationAlgebraAutomorphisms.Proofs
