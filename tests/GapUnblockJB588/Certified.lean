import GapUnblockJB588.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB588.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB588 "article.tex" using GapUnblockJB588.Proofs
