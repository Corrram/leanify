import GapRelativeCotangentClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelativeCotangentClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelativeCotangentClasses "article.tex" using GapRelativeCotangentClasses.Proofs
