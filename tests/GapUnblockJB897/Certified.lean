import GapUnblockJB897.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB897.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB897 "article.tex" using GapUnblockJB897.Proofs
