import GapNestedCongruenceClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNestedCongruenceClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNestedCongruenceClasses "article.tex" using GapNestedCongruenceClasses.Proofs
