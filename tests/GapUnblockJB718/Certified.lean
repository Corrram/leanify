import GapUnblockJB718.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB718.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB718 "article.tex" using GapUnblockJB718.Proofs
