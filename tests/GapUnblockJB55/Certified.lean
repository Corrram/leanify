import GapUnblockJB55.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB55.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB55 "article.tex" using GapUnblockJB55.Proofs
