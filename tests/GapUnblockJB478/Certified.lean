import GapUnblockJB478.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB478.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB478 "article.tex" using GapUnblockJB478.Proofs
