import GapUnblockJB890.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB890.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB890 "article.tex" using GapUnblockJB890.Proofs
