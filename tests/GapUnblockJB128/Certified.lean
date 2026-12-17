import GapUnblockJB128.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB128.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB128 "article.tex" using GapUnblockJB128.Proofs
