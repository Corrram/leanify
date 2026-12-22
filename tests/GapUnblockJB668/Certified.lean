import GapUnblockJB668.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB668.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB668 "article.tex" using GapUnblockJB668.Proofs
