import GapUnblockJB996.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB996.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB996 "article.tex" using GapUnblockJB996.Proofs
