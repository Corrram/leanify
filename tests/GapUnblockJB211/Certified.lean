import GapUnblockJB211.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB211.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB211 "article.tex" using GapUnblockJB211.Proofs
