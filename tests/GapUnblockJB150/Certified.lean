import GapUnblockJB150.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB150.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB150 "article.tex" using GapUnblockJB150.Proofs
