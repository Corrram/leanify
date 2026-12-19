import GapSimplicialHomotopyBoundary.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSimplicialHomotopyBoundary.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSimplicialHomotopyBoundary "article.tex" using GapSimplicialHomotopyBoundary.Proofs
