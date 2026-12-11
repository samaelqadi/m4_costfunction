@echo off
setlocal
cd /d "%~dp0"
if not defined DAFNY set "DAFNY=%USERPROFILE%\Downloads\dafny-4.11.0-x64-windows-2022\dafny\Dafny.exe"
if not exist "%DAFNY%" (echo Set DAFNY to the full executable path.& exit /b 2)
if exist M4Kernel-py rmdir /s /q M4Kernel-py
"%DAFNY%" build --target:py --no-verify M4Kernel.dfy > build_dafny.log 2>&1
if errorlevel 1 (type build_dafny.log & exit /b 1)
if not exist M4Kernel-py\M4Core.py (type build_dafny.log & echo Missing generated module & exit /b 1)
set M4_TEST_BACKEND=dafny
python -m unittest -v test_costfunction > dafny_execution_tests.log 2>&1
if errorlevel 1 (type dafny_execution_tests.log & exit /b 1)
type dafny_execution_tests.log
echo DAFNY COMPILED KERNEL REGRESSION PASSED - FORMAL VERIFICATION NOT RUN
