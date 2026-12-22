import GapUnblockJB851.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB851.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB851 "article.tex" using GapUnblockJB851.Proofs
