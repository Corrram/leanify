import GapUnblockJB471.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB471.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB471 "article.tex" using GapUnblockJB471.Proofs
