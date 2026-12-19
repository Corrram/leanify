import GapUnblockJB824.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB824.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB824 "article.tex" using GapUnblockJB824.Proofs
