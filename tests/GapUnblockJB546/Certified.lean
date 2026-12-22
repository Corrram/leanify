import GapUnblockJB546.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB546.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB546 "article.tex" using GapUnblockJB546.Proofs
