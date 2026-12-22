import GapUnblockJB2031.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2031.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2031 "article.tex" using GapUnblockJB2031.Proofs
