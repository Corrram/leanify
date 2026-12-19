import GapDirectedAffineCovers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDirectedAffineCovers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDirectedAffineCovers "article.tex" using GapDirectedAffineCovers.Proofs
