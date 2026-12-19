import GapUnblockJB640.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB640.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB640 "article.tex" using GapUnblockJB640.Proofs
