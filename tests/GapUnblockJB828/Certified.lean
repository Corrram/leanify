import GapUnblockJB828.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB828.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB828 "article.tex" using GapUnblockJB828.Proofs
