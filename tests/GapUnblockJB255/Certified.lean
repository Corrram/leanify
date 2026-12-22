import GapUnblockJB255.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB255.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB255 "article.tex" using GapUnblockJB255.Proofs
