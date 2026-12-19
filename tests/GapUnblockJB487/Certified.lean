import GapUnblockJB487.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB487.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB487 "article.tex" using GapUnblockJB487.Proofs
